module

public import HDHC.Defs.Compact.FirstList
public import HDHC.Proofs.Compact.AssemblyLongGain
public import HDHC.Proofs.Compact.PatchGeometry
public import HDHC.Proofs.Compact.ShapeAxioms.Forms
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Statements.Compact.LevelDecay
public import HDHC.Statements.Walk.MeanComparison

/-!
# The matrices of the first list

The matrices `A_Z`, `K_Z` of a level of the class `c`, and the length `L_Z` of a level of the first
list against the length `R = S_U U^{-3Δ}` of the cutoff.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2

namespace HDHC

namespace TrialLoad

variable {d n : ℕ}

theorem eLen_mulVec_le (A : Mat d) (v : Vec d) : eLen (A *ᵥ v) ≤ opNorm A * eLen v :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 v)

theorem opNorm_le_of_eLen {A : Mat d} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v, eLen (A *ᵥ v) ≤ t * eLen v) : opNorm A ≤ t :=
  ContinuousLinearMap.opNorm_le_bound _ ht fun x => h x.ofLp

theorem inv_smul_mat {A : Mat d} {t : ℝ} (ht : t ≠ 0) (hA : IsUnit A.det) :
    (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, inv_mul_cancel₀ ht, nonsing_inv_mul _ hA, one_smul]

/-- (6.22) for a level of the class `c`: `(2K)^{-κ} ≤ A_U`, `A_U ≤ (2K)^κ √U` and
`|K_U a| ≤ (2K)^κ |A_U a|`. -/
theorem exists_level_bounds (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (c : ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c) : ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → ∀ a : Vec d,
      eLen (F.A *ᵥ a) ≤ (2 * K) ^ κ * √F.U * eLen a ∧ eLen (F.A⁻¹ *ᵥ a) ≤ (2 * K) ^ κ * eLen a ∧
      eLen (F.Km *ᵥ a) ≤ (2 * K) ^ κ * eLen (F.A *ᵥ a) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, -, -, -, hdec⟩ := hdec d 𝔟 c (1 / 4) (((d : ℝ) + 1) / (d - 2) + 1)
    hd hc (by norm_num) (lt_min (by norm_num) (by linarith)) (by linarith)
  obtain ⟨κ, hcomp⟩ := hcomp d s C₀ (by omega)
  refine ⟨|κ|, abs_nonneg _, fun n S _ _ V K hn hK hV F hF => ?_⟩
  obtain ⟨m, κ₀, hm, hD⟩ := hdec n S V K hn hK hV F hF
  have hU := hF.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hsol : (F.walkEnv V m κ₀).HasSolutions K F.U C₀ := fun E' hE' p => by
    obtain ⟨u, hu⟩ := hD E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  obtain ⟨-, h1, -⟩ := hcomp n S (F.walkEnv V m κ₀) K F.U hK.le hU hm.environment hsol
    F.T F.Km (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)
  have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (by linarith))
  have hA := Level.posDef_A hF
  have hform : ∀ a, √F.U * a ⬝ᵥ F.T *ᵥ a = eLen (F.A *ᵥ a) ^ 2 := fun a => by
    rw [← vecNormSq_eq_eLen_sq, Level.A, CompactK1.vecNormSq_psdSqrt hM.posSemidef, Level.M,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hκ : (2 * K) ^ κ ≤ (2 * K) ^ |κ| := Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)
  have hκ0 : 0 < (2 * K) ^ κ := by positivity
  have hκ1 : 1 ≤ (2 * K) ^ |κ| := Real.one_le_rpow h2K (abs_nonneg _)
  have hκ2 : (2 * K) ^ κ ≤ ((2 * K) ^ |κ|) ^ 2 := by nlinarith
  intro a
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (eLen_nonneg _))
    have h := (h1 a).2.1
    rw [hform, vecNormSq_eq_eLen_sq] at h
    refine h.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    gcongr
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (eLen_nonneg _))
    have h := (h1 (F.A⁻¹ *ᵥ a)).1
    rw [hform, mulVec_inv_mulVec hA.det_pos.ne', vecNormSq_eq_eLen_sq,
      Real.rpow_neg (by linarith), inv_mul_le_iff₀ hκ0] at h
    refine h.trans ?_
    rw [mul_pow]
    gcongr
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (eLen_nonneg _))
    have h := (h1 a).2.2
    rw [hform, vecNormSq_eq_eLen_sq] at h
    refine h.trans ?_
    rw [mul_pow]
    gcongr

section
variable {S : Type*} [MeasurableSpace S] {𝔟 : CompactBase} {V : CellEnv d S} {c η : ℝ} {N₁ : ℕ}
  {F : Level d n S} {G : ℕ → Level d n S}

/-- A member of the first list is below `Λ_U`. -/
theorem _root_.HDHC.IsFirstList.isChainBelow (h : IsFirstList 𝔟 V c η N₁ F G) {i : ℕ}
    (hi : i ≤ N₁) :
    IsChainBelow V 𝔟.compare c (N₁ - i + 1) F (G i) := by
  have h1 : ∀ j, ∀ l ≤ N₁, j ≤ l → IsChainBelow V 𝔟.compare c j (G l) (G (l - j)) := by
    intro j
    induction j with
    | zero => intro l _ _; rfl
    | succ j ih =>
      intro l hl hj
      have h2 := (h.step (l - 1) (by omega)).1
      rw [show l - 1 + 1 = l by omega] at h2
      have h3 := ih (l - 1) (by omega) (by omega)
      rw [show l - 1 - j = l - (j + 1) by omega] at h3
      exact ⟨G (l - 1), h.level _ (by omega), h2, h3⟩
  have h4 := h1 (N₁ - i) N₁ le_rfl (Nat.sub_le _ _)
  rw [show N₁ - (N₁ - i) = i by omega] at h4
  exact ⟨G N₁, h.level _ le_rfl, h.last, h4⟩

theorem _root_.HDHC.IsFirstList.U_le (h : IsFirstList 𝔟 V c η N₁ F G) {i : ℕ} (hi : i ≤ N₁) :
    (G i).U ≤ F.U ^ (1 - η) := by
  have h1 : ∀ j, i + j ≤ N₁ → (G i).U ≤ (G (i + j)).U := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; exact (ih (by omega)).trans (h.step (i + j) (by omega)).1.le
  have h2 := h1 (N₁ - i) (by omega)
  rwa [show i + (N₁ - i) = N₁ by omega, h.last_U] at h2

end

/-- The lengths of the first list against the cutoff: `S_Z ≤ R` and `L_Z ≤ R A_U` up to powers of
`2K`; also `A_Z ≤ A_U`, `1 ≤ A_U`, and all matrices are polynomially bounded. -/
theorem exists_list_geometry (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ) (hd : 3 ≤ d) (hE₀ : IsThreshold d 𝔟 E₀)
    (hβ : IsShape β e) (hη : 0 < η) (hη1 : η < 1) (hexp : 3 * Δ - β * η ≤ 0) (N₁ : ℕ) (c E : ℝ)
    (hc : 1 ≤ c) (hE : E₀ e c ≤ E) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (F : Level d n S) (G : ℕ → Level d n S), IsLevel V c F →
    IsFirstList 𝔟 V c η N₁ F G → ∀ i ≤ N₁,
      let R := F.radius β e E K * F.U ^ (-(3 * Δ))
      0 < R ∧ 0 < (G i).radius β e E K ∧ (G i).radius β e E K ≤ (2 * K) ^ A * R ∧
      (∀ v, eLen ((R • F.A)⁻¹ *ᵥ ((G i).L β e E K *ᵥ v)) ≤ (2 * K) ^ A * eLen v) ∧
      (∀ v, eLen (F.A⁻¹ *ᵥ ((G i).A *ᵥ v)) ≤ (2 * K) ^ A * eLen v) ∧
      (∀ v, eLen (F.A⁻¹ *ᵥ v) ≤ (2 * K) ^ A * eLen v) ∧
      opNorm ((G i).L β e E K) + opNorm ((G i).L β e E K)⁻¹ ≤ (2 * K * F.U) ^ A ∧
      opNorm (G i).Km ≤ (2 * K * F.U) ^ A ∧ opNorm (G i).A⁻¹ ≤ (2 * K) ^ A ∧
      F.U / (G i).U * (G i).radius β e E K ^ 2 ≤
        (2 * K) ^ A * F.U ^ (6 * Δ - (2 * β - 1) * η) * R ^ 2 := by
  obtain ⟨κ, hκ, hlev⟩ := exists_level_bounds hdec hcomp d 𝔟 c hd hc
  choose C hC hthr using fun N => hE₀.two_levels e c N hβ.quarter_le hβ.le_half hc
  set C' : ℝ := ∑ j ∈ Finset.range (N₁ + 2), C j with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun j _ => hC j
  have hCle : ∀ j ≤ N₁ + 1, C j ≤ C' := fun j hj =>
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 (by omega))
  have hβ0 : 0 < β := by linarith [hβ.half_lt]
  have hE0 : 0 ≤ E := (hE₀.nonneg e c).trans hE
  set A : ℝ := 2 * C' + 2 * κ + E + β + 3 with hA
  refine ⟨A, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F G hF hL i hi R
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have hrad : ∀ {W : Level d n S}, IsLevel V c W → 1 ≤ W.radius β e E K := fun {W} hW =>
    (Real.one_le_rpow hW.one_le hβ0.le).trans
      (hE₀.one_level β e c E hβ hc hE n S V K hn hK hV W hW).1
  have hSU := hrad hF
  have hSZ := hrad (hL.level i hi)
  have hZ := hL.level i hi
  have hZ1 := hZ.one_le
  obtain ⟨-, h2, h3, -, -, -⟩ := hthr (N₁ - i + 1) β E hβ hE n S V K hn hK hV F (G i) hF
    (hL.isChainBelow hi)
  have hself := (hthr 0 β E hβ hE n S V K hn hK hV (G i) (G i) hZ rfl).2.2.2.2.2
  have hKC : ∀ {t : ℝ}, t ≤ A → (2 * K) ^ t ≤ (2 * K) ^ A := fun ht =>
    Real.rpow_le_rpow_of_exponent_le h2K ht
  have hC1 := hCle (N₁ - i + 1) (by omega)
  have hC0 := hCle 0 (by omega)
  have hR : 0 < R := mul_pos (by linarith) (Real.rpow_pos_of_pos hU0 _)
  have hZU : (G i).U ≤ F.U := by
    exact (hL.U_le hi).trans ((Real.rpow_le_rpow_of_exponent_le hU
      (by linarith : 1 - η ≤ 1)).trans_eq (Real.rpow_one _))
  have hratio : (G i).U / F.U ≤ F.U ^ (-η) := by
    rw [div_le_iff₀ hU0]
    refine (hL.U_le hi).trans_eq ?_
    nth_rw 3 [← Real.rpow_one F.U]
    rw [← Real.rpow_add hU0]
    congr 1; ring
  rw [div_le_iff₀ (by linarith)] at h2
  have hgain : F.U / (G i).U * (G i).radius β e E K ^ 2 ≤
      (2 * K) ^ A * F.U ^ (6 * Δ - (2 * β - 1) * η) * R ^ 2 := by
    set t := (G i).U / F.U with ht
    have ht0 : 0 < t := by positivity
    have e1 : F.U / (G i).U = t⁻¹ := (inv_div _ _).symm
    have h5 : (G i).radius β e E K ^ 2 ≤
        ((2 * K) ^ C' * t ^ β * F.radius β e E K) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) (h2.trans ?_) 2
      gcongr
    have e2 : t⁻¹ * (t ^ β) ^ 2 = t ^ (2 * β - 1) := by
      rw [← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht0.le, Real.rpow_sub_one ht0.ne',
        mul_comm β]
      push_cast; field_simp
    have h6 : t ^ (2 * β - 1) ≤ F.U ^ (-((2 * β - 1) * η)) := by
      refine (Real.rpow_le_rpow ht0.le hratio (by linarith [hβ.half_lt])).trans_eq ?_
      rw [← Real.rpow_mul hU0.le]; congr 1; ring
    have e3 : R ^ 2 = F.radius β e E K ^ 2 * F.U ^ (-(6 * Δ)) := by
      rw [show R = F.radius β e E K * F.U ^ (-(3 * Δ)) from rfl, mul_pow,
        ← Real.rpow_natCast (F.U ^ (-(3 * Δ))), ← Real.rpow_mul hU0.le]
      congr 2; push_cast; ring
    have e4 : ((2 * K) ^ C') ^ 2 = (2 * K) ^ (2 * C') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
    have e5 : F.U ^ (6 * Δ - (2 * β - 1) * η) * F.U ^ (-(6 * Δ)) =
        F.U ^ (-((2 * β - 1) * η)) := by
      rw [← Real.rpow_add hU0]; congr 1; ring
    calc _ ≤ t⁻¹ * ((2 * K) ^ C' * t ^ β * F.radius β e E K) ^ 2 := by rw [e1]; gcongr
      _ = ((2 * K) ^ C') ^ 2 * (t⁻¹ * (t ^ β) ^ 2) * F.radius β e E K ^ 2 := by ring
      _ ≤ (2 * K) ^ A * F.U ^ (-((2 * β - 1) * η)) * F.radius β e E K ^ 2 := by
        rw [e2, e4]
        refine mul_le_mul_of_nonneg_right (mul_le_mul (hKC (by linarith)) h6 (by positivity)
          (by positivity)) (sq_nonneg _)
      _ = _ := by rw [e3, ← e5]; ring
  have hSR : (G i).radius β e E K ≤ (2 * K) ^ C' * R := by
    refine h2.trans ?_
    have h4 : ((G i).U / F.U) ^ β ≤ F.U ^ (-(3 * Δ)) := by
      refine (Real.rpow_le_rpow (by positivity) hratio hβ0.le).trans ?_
      rw [← Real.rpow_mul hU0.le]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    calc _ ≤ (2 * K) ^ C' * F.U ^ (-(3 * Δ)) * F.radius β e E K := by gcongr
      _ = _ := by ring
  have hAA : ∀ v, eLen (F.A⁻¹ *ᵥ ((G i).A *ᵥ v)) ≤ (2 * K) ^ C' * eLen v := fun v => by
    rw [mulVec_mulVec]
    refine (eLen_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (h3.trans ?_) (eLen_nonneg _))
    exact Real.rpow_le_rpow_of_exponent_le h2K hC1
  have hAdet : IsUnit F.A.det := (Level.posDef_A hF).det_pos.ne'.isUnit
  have hAZ := Level.posDef_A hZ
  have hpow : ∀ {t : ℝ}, 0 ≤ t → t ≤ A → (2 * K) ^ t ≤ (2 * K * F.U) ^ A := fun h0 ht =>
    (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) h0).trans
      (Real.rpow_le_rpow_of_exponent_le h2KU ht)
  have hinvZ : opNorm (G i).A⁻¹ ≤ (2 * K) ^ κ :=
    opNorm_le_of_eLen (by positivity) fun v => (hlev n S V K hn hK hV _ hZ v).2.1
  have hroot : √(G i).U ≤ F.U ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; gcongr
  refine ⟨hR, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, hinvZ.trans (hKC (by linarith)),
    hgain⟩
  · exact hSR.trans (mul_le_mul_of_nonneg_right (hKC (by linarith)) hR.le)
  · intro v
    have e1 : (R • F.A)⁻¹ *ᵥ ((G i).L β e E K *ᵥ v) =
        ((G i).radius β e E K / R) • (F.A⁻¹ *ᵥ ((G i).A *ᵥ v)) := by
      rw [inv_smul_mat hR.ne' hAdet, Level.L, smul_mulVec, smul_mulVec, mulVec_smul,
        smul_smul, div_eq_inv_mul]
    rw [e1, eLen_smul, abs_of_pos (by positivity)]
    have h6 : (G i).radius β e E K / R ≤ (2 * K) ^ C' := (div_le_iff₀ hR).2 hSR
    calc _ ≤ (2 * K) ^ C' * ((2 * K) ^ C' * eLen v) :=
          mul_le_mul h6 (hAA v) (eLen_nonneg _) (by positivity)
      _ = (2 * K) ^ (C' + C') * eLen v := by rw [Real.rpow_add h2K0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hKC (by linarith)) (eLen_nonneg _)
  · exact fun v => (hAA v).trans (mul_le_mul_of_nonneg_right (hKC (by linarith)) (eLen_nonneg _))
  · exact fun v => (hlev n S V K hn hK hV F hF v).2.1.trans
      (mul_le_mul_of_nonneg_right (hKC (by linarith)) (eLen_nonneg _))
  · have h7 : opNorm ((G i).L β e E K) ≤ (2 * K * F.U) ^ (A - 1) := by
      refine hself.trans ?_
      rw [Real.mul_rpow h2K0.le hU0.le]
      have h8 : (G i).U ^ (β + 1 / 2) ≤ F.U ^ (A - 1) :=
        (Real.rpow_le_rpow (by linarith) hZU (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
      have h9 : (2 * K) ^ (C 0 + E) ≤ (2 * K) ^ (A - 1) :=
        Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
      gcongr
    have h10 : opNorm ((G i).L β e E K)⁻¹ ≤ (2 * K * F.U) ^ (A - 1) := by
      have e2 : ((G i).L β e E K)⁻¹ = ((G i).radius β e E K)⁻¹ • (G i).A⁻¹ :=
        inv_smul_mat (by linarith) hAZ.det_pos.ne'.isUnit
      rw [e2]
      refine opNorm_le_of_eLen (by positivity) fun v => ?_
      rw [smul_mulVec, eLen_smul, abs_of_pos (by positivity)]
      calc _ ≤ 1 * ((2 * K) ^ κ * eLen v) := mul_le_mul (inv_le_one_of_one_le₀ hSZ)
            ((hlev n S V K hn hK hV _ hZ v).2.1) (eLen_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _)
          exact (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hκ).trans
            (Real.rpow_le_rpow_of_exponent_le h2KU (by linarith))
    have h11 : 2 * (2 * K * F.U) ^ (A - 1) ≤ (2 * K * F.U) ^ A := by
      have : (2 * K * F.U) ^ A = (2 * K * F.U) ^ (A - 1) * (2 * K * F.U) := by
        rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
      rw [this, mul_comm]
      gcongr
      nlinarith
    linarith
  · refine opNorm_le_of_eLen (by positivity) fun v => ?_
    obtain ⟨g1, -, g3⟩ := hlev n S V K hn hK hV _ hZ v
    refine (g3.trans (mul_le_mul_of_nonneg_left g1 (by positivity))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _)
    calc (2 * K) ^ κ * ((2 * K) ^ κ * √(G i).U) = (2 * K) ^ (κ + κ) * √(G i).U := by
          rw [Real.rpow_add h2K0]; ring
      _ ≤ (2 * K) ^ A * F.U ^ A := by
          refine mul_le_mul (hKC (by linarith)) (hroot.trans ?_) (Real.sqrt_nonneg _)
            (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
      _ = _ := (Real.mul_rpow h2K0.le hU0.le).symm

end TrialLoad

end HDHC
