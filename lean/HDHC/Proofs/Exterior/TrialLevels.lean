module

public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Statements.Compact.ChainExistence

/-!
# The levels of the trial

The first list of C20a below a level `F`, the length `n_*`, and the comparison of the forms `𝒢_U` of
two levels.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The class constant of a chain with `N₁ + 1` reductions, and all direct reductions. -/
theorem IsChainConst.level_children {d : ℕ} {𝔟 : CompactBase} {cN : ℝ → ℕ → ℝ}
    (hcN : IsChainConst d 𝔟 cN) {c : ℝ} (hc : 1 ≤ c) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} {S : Type}
    [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n) (hK : 1 < K)
    (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F) :
    IsLevel V (cN c N) F ∧ HasChildren 𝔟 (LevelClass.all d) (cN c N) V K F := by
  have key : ∀ U : ℝ, 1 ≤ U → U ≤ F.U → IsLevel V (cN c N) F ∧
      ∃ G : Level d n S, G.U = U ∧ IsLevel V (cN c N) G ∧ IsReduction V 𝔟.compare G F := by
    intro U hU hUF
    obtain ⟨G, hG0, hG, hred⟩ := hcN.chain c N hc n S V K hn hK hV F hF
      (fun j => if j = 0 then F.U else U) (by simp)
      (fun i j hij => by
        by_cases hi : i = 0
        · by_cases hj : j = 0 <;> simp [hi, hj, hUF]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj])
      (fun j => by by_cases hj : j = 0 <;> simp [hj, hU, hF.one_le])
    have h0 := (hG 0 (by omega)).2
    have h1 := hG 1 hN
    have h2 := hred 0 (by omega)
    rw [hG0] at h0 h2
    exact ⟨h0, G 1, by simpa using h1.1, h1.2, h2⟩
  refine ⟨(key F.U hF.one_le le_rfl).1, trivial, fun i hUF => ?_⟩
  obtain ⟨-, G, h1, h2, h3⟩ := key _ (one_le_pow₀ (by norm_num)) hUF.le
  exact ⟨G, h1, h2, h3, trivial⟩

/-- The two lists of a level exist, above a power of `2K`. -/
theorem exists_isStripChain {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} (hE₀ : IsThreshold d 𝔟 E₀)
    {cN : ℝ → ℕ → ℝ} (hcN : IsChainConst d 𝔟 cN) {c : ℝ} (hc : 1 ≤ c) {N₁ : ℕ} (hN₁ : 1 ≤ N₁)
    {E : ℝ} (hE : E₀ (1 / 4) (cN c (N₁ + 1)) ≤ E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → (2 * K) ^ C ≤ F.U →
      ∃ (G : ℕ → Level d n S) (i₀ : ℕ), IsStripChain 𝔟 V (cN c (N₁ + 1)) E K N₁ F G i₀ := by
  have hc1 : 1 ≤ cN c (N₁ + 1) := by
    have := hcN.mono c hc (Nat.zero_le (N₁ + 1))
    rw [hcN.zero c hc] at this
    linarith
  have hshape : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨C, hC, htwo⟩ := hE₀.two_levels (1 / 4) (cN c (N₁ + 1)) 1 le_rfl (by norm_num) hc1
  have hs : (0 : ℝ) < Exterior.sig / 2 := by norm_num [Exterior.sig]
  refine ⟨C / (Exterior.sig / 2), by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF hbig
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 0 < 2 * K := by linarith
  have hη : (0 : ℝ) < Exterior.eta ∧ Exterior.eta < 1 := by norm_num [Exterior.eta]
  have hN0 : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  -- the exponents of the levels, the first one for `F`
  set p : ℕ → ℝ := fun j => if j = 0 then 1 else
    (1 - Exterior.eta) * max (1 - ((j : ℝ) - 1) / N₁) 0 with hp
  have hp1 : ∀ j, p (j + 1) = (1 - Exterior.eta) * max (1 - (j : ℝ) / N₁) 0 := fun j => by
    simp [hp]
  have hp0 : ∀ j, 0 ≤ p j := fun j => by
    rcases j with _ | j
    · simp [hp]
    · rw [hp1]
      exact mul_nonneg (by linarith) (le_max_right _ _)
  have hpa : Antitone p := by
    refine antitone_nat_of_succ_le fun j => ?_
    rcases j with _ | j
    · rw [hp1]
      have : max (1 - ((0 : ℕ) : ℝ) / N₁) 0 = 1 := by simp
      rw [this]
      simp only [hp, ite_true]
      linarith
    · rw [hp1, hp1]
      refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by linarith)
      push_cast
      gcongr
      linarith
  obtain ⟨G, hG0, hG, hred⟩ := hcN.chain c (N₁ + 1) hc n S V K hn hK hV F hF
    (fun j => F.U ^ p j) (by simp [hp])
    (fun i j hij => Real.rpow_le_rpow_of_exponent_le hU (hpa hij))
    (fun j => Real.one_le_rpow hU (hp0 j))
  -- the list in increasing order
  set H : ℕ → Level d n S := fun i => G (N₁ + 1 - i) with hH
  have hHlev : ∀ i, IsLevel V (cN c (N₁ + 1)) (H i) := fun i => (hG _ (by omega)).2
  have hHU : ∀ i ≤ N₁, (H i).U = F.U ^ ((1 - Exterior.eta) * ((i : ℝ) / N₁)) := by
    intro i hi
    have h1 := (hG (N₁ + 1 - i) (by omega)).1
    simp only [hH]
    rw [h1, show N₁ + 1 - i = (N₁ - i) + 1 by omega, hp1, Nat.cast_sub hi]
    congr 2
    rw [show (1 : ℝ) - ((N₁ : ℝ) - i) / N₁ = i / N₁ by field_simp; ring,
      max_eq_left (by positivity)]
  have hF' : IsLevel V (cN c (N₁ + 1)) F := by
    have := (hG 0 (by omega)).2
    rwa [hG0] at this
  have hred' : IsReduction V 𝔟.compare (H N₁) F := by
    have := hred 0 (by omega)
    rw [hG0] at this
    simpa [hH] using this
  have htop : (H N₁).U = F.U ^ (1 - Exterior.eta) := by
    rw [hHU N₁ le_rfl, div_self hN0.ne', mul_one]
  -- the last length
  set SF := F.radius Exterior.bet (1 / 4) E K
  set SW := (H N₁).radius Exterior.bet (1 / 4) E K
  have h1F := hE₀.one_level Exterior.bet (1 / 4) _ E hshape hc1 hE n S V K hn hK hV F hF'
  have h1W := hE₀.one_level Exterior.bet (1 / 4) _ E hshape hc1 hE n S V K hn hK hV (H N₁)
    (hHlev N₁)
  have hSF : 0 < SF := lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _) h1F.1
  have hSW : 0 < SW := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (by linarith [(hHlev N₁).one_le]) _) h1W.1
  have h2 := (htwo Exterior.bet E hshape hE n S V K hn hK hV F (H N₁) hF'
    ⟨H N₁, hHlev N₁, hred', rfl⟩).2.1
  have hratio : ((H N₁).U / F.U) ^ Exterior.bet ≤ 1 := by
    refine Real.rpow_le_one (div_nonneg (by linarith [(hHlev N₁).one_le]) hU0.le) ?_
      (by norm_num [Exterior.bet, Exterior.eps])
    exact (div_le_one hU0).2 hred'.le
  have hCs : (2 * K) ^ C ≤ F.U ^ (Exterior.sig / 2) := by
    calc (2 * K) ^ C = ((2 * K) ^ (C / (Exterior.sig / 2))) ^ (Exterior.sig / 2) := by
          rw [← Real.rpow_mul h2K.le, div_mul_cancel₀ _ hs.ne']
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hbig hs.le
  have hle : SW ≤ SF * F.U ^ (Exterior.sig / 2) := by
    have h3 : SW / SF ≤ (2 * K) ^ C := h2.trans (mul_le_of_le_one_right (by positivity) hratio)
    rw [div_le_iff₀ hSF] at h3
    calc SW ≤ (2 * K) ^ C * SF := h3
      _ ≤ F.U ^ (Exterior.sig / 2) * SF := by gcongr
      _ = _ := mul_comm _ _
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near ((one_le_div hSW).2 hle) (one_lt_two (α := ℝ))
  rw [le_div_iff₀ hSW] at hi1
  rw [div_lt_iff₀ hSW] at hi2
  refine ⟨H, i + 1, fun i _ => hHlev i, ?_, fun i hi => ⟨?_, ?_⟩, hred', htop, hi2.le, ?_⟩
  · rw [hHU 0 (Nat.zero_le _)]
    simp
  · have := hred (N₁ - i) (by omega)
    simp only [hH]
    rwa [show N₁ + 1 - i = N₁ - i + 1 by omega, show N₁ + 1 - (i + 1) = N₁ - i by omega]
  · rw [hHU i (by omega), hHU (i + 1) (by omega), ← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    push_cast
    have : (1 - Exterior.eta) * (1 / (N₁ : ℝ)) ≤ 1 / N₁ :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    calc (1 - Exterior.eta) * (((i : ℝ) + 1) / N₁) =
          (1 - Exterior.eta) * (1 / N₁) + (1 - Exterior.eta) * (i / N₁) := by ring
      _ ≤ _ := by linarith
  · rw [pow_succ]
    linarith

/-- (6.22) for a reduction `G` of `F`: `𝒢_G ≤ κ (U_F / U_G) 𝒢_F`. -/
theorem form_le_of_isReduction (hcomp : MeanComparison.Stmt) {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {S : Type}
    [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {K c κ c₀ : ℝ} (hK : 1 ≤ K)
    (hκ : 1 ≤ κ) {s : WalkConst} {F G : Level d n S} (hF : IsLevel V c F) (hG : IsLevel V c G)
    (hr : IsReduction V κ G F) {m m' : Sample d S → Contact d n → ℝ} {κ₀ κ₀' : ℝ}
    (hE : (F.walkEnv V m κ₀).IsEnvironment s K F.U)
    (hs : (F.walkEnv V m κ₀).HasSolutions K F.U c₀)
    (hE' : (G.walkEnv V m' κ₀').IsEnvironment s K G.U)
    (hs' : (G.walkEnv V m' κ₀').HasSolutions K G.U c₀) (b : BlockVec d) :
    G.form b ≤ κ * (F.U / G.U) * F.form b := by
  obtain ⟨c', h⟩ := hcomp d s c₀ hd
  have hU := hF.one_le
  have hZ := hG.one_le
  have h2 : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < √G.U := Real.sqrt_pos.2 (by linarith)
  refine (((h n S (F.walkEnv V m κ₀) K F.U hK hU hE hs F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)).2.2 (G.walkEnv V m' κ₀') G.U κ hZ hr.le hκ
    hE' rfl hs' ?_ G.T G.Km (Level.isMeanMatrix_walkEnv hG.isMeanMatrix m' κ₀')).1 b.1 b.2).2
  filter_upwards [unitPrice_le_of_isReduction hF hG hr, hr.price_le] with x hx hx' v k hk
  refine ⟨hx 0 v k hk, ?_⟩
  have h1 := (hx' 0 v k hk).1
  change unitPrice G.U (G.field x 0) v k ≤ κ * (F.U / G.U) * unitPrice F.U (F.field x 0) v k
  rw [F.unitPrice_field, G.unitPrice_field]
  rw [Real.sqrt_div (by linarith)] at h1
  calc (√G.U)⁻¹ * price (G.net (x 0)) v k
      ≤ (√G.U)⁻¹ * (κ * (√F.U / √G.U) * price (F.net (x 0)) v k) := by gcongr
    _ = κ * (√F.U ^ 2 / √G.U ^ 2) * ((√F.U)⁻¹ * price (F.net (x 0)) v k) := by field_simp
    _ = _ := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]

end HDHC
