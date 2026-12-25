module

public import HDHC.Statements.Compact.ChainExistence
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Exterior.LevelMeans
import HDHC.Proofs.Network.Closing
import HDHC.Proofs.Network.PriceDuality
import HDHC.Proofs.ThreeStart.Voltage
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor

/-!
# Chains of reductions

Target `ChainExistence.Stmt`.

The networks are those of `LevelNetworks.Stmt`, taken in each cell with the least index `i` with
`c H^c ≤ 2^i`, along the list of the given levels without repetitions. So the class constant of the
member number `k` is `c_k (2^i)^{c_k} ≤ c_k (2c)^{c_k} H^{c c_k}`. The mean matrices of the lower
levels are given by `exists_isLevel`, with the solutions from `LimitVoltage.Stmt`.
-/

public section

open Matrix MeasureTheory

namespace HDHC

namespace CompactK1

variable {d n : ℕ}

/-- The list of the levels below `R` on the way to `Z j`, without repetitions. -/
private noncomputable def levelList (R : ℝ) (Z : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | j + 1 => if Z (j + 1) < pathLevel R (levelList R Z j) then Z (j + 1) :: levelList R Z j
      else levelList R Z j

private theorem levelList_spec {R : ℝ} {Z : ℕ → ℝ} (h0 : Z 0 = R) (ha : Antitone Z)
    (h1 : ∀ j, 1 ≤ Z j) (j : ℕ) :
    pathLevel R (levelList R Z j) = Z j ∧ IsLevelPath R (levelList R Z j) ∧
      (levelList R Z j).length ≤ j := by
  induction j with
  | zero => exact ⟨h0.symm, trivial, le_rfl⟩
  | succ j ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    rw [levelList]
    split_ifs with h
    · exact ⟨rfl, ⟨h1 _, h, h3⟩, Nat.succ_le_succ h4⟩
    · refine ⟨?_, h3, h4.trans (Nat.le_succ j)⟩
      rw [h2] at h ⊢
      exact le_antisymm (not_lt.1 h) (ha (Nat.le_succ j))

/-- The comparison (4.3) of one cell, from the level `U` to the level `W ≤ U`, with constant `P`. -/
private structure CellReduction (P U W : ℝ) (B A : CellMap d n) : Prop where
  energy_le : ∀ f : Terminal d n → ℝ,
    energy B f ≤ P * √(U / W) * energy A f ∧ energy A f ≤ P * √(U / W) * energy B f
  pairing_le : ∀ v f : Terminal d n → ℝ,
    |pairing B v f + pairing A f v| ≤ P * √(√(U / W)) * √(energy A v * energy B f)
  price_le : ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
    price B f h ≤ P * √(U / W) * price A f h ∧ price A f h ≤ P * √(U / W) * price B f h

theorem sq_pairing_add_le {A : CellMap d n} (hA : IsNetwork A)
    (v f : Terminal d n → ℝ) :
    (pairing A v f + pairing A f v) ^ 2 ≤ 4 * (energy A v * energy A f) := by
  have h : ∀ t : ℝ, 0 ≤ energy A f * (t * t) + (pairing A v f + pairing A f v) * t +
      energy A v := by
    intro t
    refine (hA.energy_nonneg (v + t • f)).trans_eq ?_
    simp only [energy, pairing_eq_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h1 := discrim_le_zero h
  rw [discrim] at h1
  linarith only [h1]

/-- A level is a reduction of itself. -/
private theorem cellReduction_self {P U : ℝ} (hP : 2 ≤ P) (hU : 0 < U) {A : CellMap d n}
    (hn : IsNetwork A) (hi : IsIrreducible A) : CellReduction P U U A A := by
  have hP1 : 1 ≤ P := le_trans one_le_two hP
  have h1 : √(U / U) = 1 := by rw [div_self hU.ne', Real.sqrt_one]
  refine ⟨fun f => ?_, fun v f => ?_, fun f h hh => ?_⟩
  · have := le_mul_of_one_le_left (hn.energy_nonneg f) hP1
    rw [h1, mul_one]
    exact ⟨this, this⟩
  · have h2 := mul_nonneg (hn.energy_nonneg v) (hn.energy_nonneg f)
    rw [h1, Real.sqrt_one, mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _))
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h2]
    exact (sq_pairing_add_le hn v f).trans_eq (by ring)
  · have := le_mul_of_one_le_left (PriceN2.price_nonneg hn hi f hh) hP1
    rw [h1, mul_one]
    exact ⟨this, this⟩

private theorem energy_single (A : CellMap d n) (a : Terminal d n) :
    energy A (Pi.single a 1 : Terminal d n → ℝ) = A a a := by
  rw [energy, pairing_eq_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply]

/-- The least index `i` with `B ≤ 2^i`, for `B ≥ 1`, up to one. -/
private theorem two_pow_ceil_logb {B : ℝ} (hB : 1 ≤ B) :
    B ≤ (2 : ℝ) ^ ⌈Real.logb 2 B⌉₊ ∧ (2 : ℝ) ^ ⌈Real.logb 2 B⌉₊ ≤ 2 * B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have h2 : (2 : ℝ) ^ Real.logb 2 B = B := Real.rpow_logb two_pos (by norm_num) hB0
  have hl : 0 ≤ Real.logb 2 B := Real.logb_nonneg one_lt_two hB
  rw [← Real.rpow_natCast]
  constructor
  · conv_lhs => rw [← h2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one hl).le).trans_eq ?_
    rw [Real.rpow_add two_pos, h2, Real.rpow_one, mul_comm]

end CompactK1

open CompactK1 in
/-- D3, N3: class constants of chains. -/
theorem ChainExistence.proof_of (hlim : LimitVoltage.Stmt) : ChainExistence.Stmt := by
  intro d 𝔟 hd h2000
  have hP2 : (2 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
  obtain ⟨ck, hck, hnet⟩ := LevelNetworks.proof d (by omega)
  set D : ℕ → ℝ := fun N => ∑ k ∈ Finset.range (N + 1), ck k with hD
  have hck0 : ∀ k, 0 ≤ ck k := fun k => zero_le_one.trans (hck k)
  have hkD : ∀ k N, k ≤ N → ck k ≤ D N := fun k N h =>
    Finset.single_le_sum (fun i _ => hck0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have hD1 : ∀ N, 1 ≤ D N := fun N => (hck 0).trans (hkD 0 N (Nat.zero_le N))
  set g : ℝ → ℕ → ℝ := fun c N => D N * (2 * c) ^ D N + c * D N with hg
  have hgpow : ∀ c N, 1 ≤ c → 0 ≤ D N * (2 * c) ^ D N := fun c N hc =>
    mul_nonneg (zero_le_one.trans (hD1 N)) (Real.rpow_nonneg (by linarith only [hc]) _)
  have hcg : ∀ c N, 1 ≤ c → c ≤ g c N := fun c N hc =>
    (le_mul_of_one_le_right (zero_le_one.trans hc) (hD1 N)).trans
      (le_add_of_nonneg_left (hgpow c N hc))
  set cN : ℝ → ℕ → ℝ := fun c N => if N = 0 then c else g c N with hcN
  have hccN : ∀ c N, 1 ≤ c → c ≤ cN c N := by
    intro c N hc
    rw [hcN]; dsimp only
    split_ifs
    exacts [le_rfl, hcg c N hc]
  refine ⟨cN, ⟨fun c _ => by simp [hcN], fun c hc N M hNM => ?_, ?_⟩⟩
  · by_cases hN : N = 0
    · have : cN c N = c := by simp [hcN, hN]
      rw [this]
      exact hccN c M hc
    have hM : M ≠ 0 := by omega
    have hDm : D N ≤ D M := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hNM)) fun k _ _ => hck0 k
    simp only [hcN, hN, hM, ite_false, hg]
    refine add_le_add (mul_le_mul hDm
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hc]) hDm)
      (Real.rpow_nonneg (by linarith only [hc]) _) (zero_le_one.trans (hD1 M)))
      (mul_le_mul_of_nonneg_left hDm (zero_le_one.trans hc))
  intro c N hc n S _ _ V K hn hK hV F hF Z hZ0 hZa hZ1
  have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
  obtain ⟨net, hmeas, hnil, hpath⟩ := hnet n F.U hF.one_le
  have hspec := levelList_spec hZ0 hZa hZ1
  set i : S → ℕ := fun s => ⌈Real.logb 2 (c * V.weight s ^ c)⌉₊ with hi
  set nj : ℕ → S → CellMap d n := fun j s => net (levelList F.U Z j) (i s) (F.net s) with hnj
  have hnj0 : ∀ s, nj 0 s = F.net s := fun s => hnil (i s) (F.net s)
  -- the facts in one cell
  have hcell : ∀ s : S, 1 ≤ V.weight s → InClass (√F.U) (c * V.weight s ^ c) (F.net s) →
      ∀ j, InClass (√(Z j)) (ck (levelList F.U Z j).length *
          ((2 : ℝ) ^ i s) ^ ck (levelList F.U Z j).length) (nj j s) ∧
        IsNetwork (nj j s) ∧ IsIrreducible (nj j s) ∧
        CellReduction 𝔟.compare (Z j) (Z (j + 1)) (nj (j + 1) s) (nj j s) := by
    intro s hH hs j
    have hB : 1 ≤ c * V.weight s ^ c :=
      one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hH hc0)
    have hcl : InClass (√F.U) (2 ^ i s) (F.net s) :=
      inClass_mono (Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le))
        (zero_lt_one.trans_le hB) (two_pow_ceil_logb hB).1 hs
    obtain ⟨hlev, hlp, -⟩ := hspec j
    obtain ⟨h1, h2, h3⟩ := hpath (i s) (F.net s) hcl _ hlp
    rw [hlev] at h1 h3
    have hZ0j : 0 < Z j := zero_lt_one.trans_le (hZ1 j)
    have hn : IsNetwork (nj j s) := h1.isNetwork (Real.sqrt_pos.2 hZ0j)
    refine ⟨h1, hn, h2, ?_⟩
    by_cases hlt : Z (j + 1) < Z j
    · have hnext : nj (j + 1) s = net (Z (j + 1) :: levelList F.U Z j) (i s) (F.net s) := by
        have : levelList F.U Z (j + 1) = Z (j + 1) :: levelList F.U Z j := by
          rw [levelList, hlev, ite_eq_left hlt]
        simp only [hnj, this]
      obtain ⟨e1, e2, e3⟩ := h3 (Z (j + 1)) (hZ1 _) hlt
      rw [hnext]
      have hs0 := Real.sqrt_nonneg (Z j / Z (j + 1))
      have hs1 := Real.sqrt_nonneg (√(Z j / Z (j + 1)))
      have h128 : (128 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
      have h12 : (12 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
      refine ⟨fun f => ⟨?_, ?_⟩, fun v f => ?_, fun f h hh => ⟨?_, ?_⟩⟩
      · exact (e1 f).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h128 hs0) (hn.energy_nonneg f))
      · have hB' := (hpath (i s) (F.net s) hcl (Z (j + 1) :: levelList F.U Z j)
          ⟨hZ1 _, by rwa [hlev], hlp⟩).1.isNetwork
            (Real.sqrt_pos.2 (zero_lt_one.trans_le (hZ1 (j + 1))))
        exact (e1 f).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h128 hs0) (hB'.energy_nonneg f))
      · exact (e2 v f).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h12 hs1) (Real.sqrt_nonneg _))
      · exact (e3 f h hh).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2000 hs0) (PriceN2.price_nonneg hn h2 f hh))
      · have hB' := hpath (i s) (F.net s) hcl (Z (j + 1) :: levelList F.U Z j)
          ⟨hZ1 _, by rwa [hlev], hlp⟩
        have hBn := hB'.1.isNetwork (Real.sqrt_pos.2 (zero_lt_one.trans_le (hZ1 (j + 1))))
        exact (e3 f h hh).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2000 hs0) (PriceN2.price_nonneg hBn hB'.2.1 f hh))
    · have heq : Z (j + 1) = Z j := le_antisymm (hZa (Nat.le_succ j)) (not_lt.1 hlt)
      have hnext : nj (j + 1) s = nj j s := by
        have : levelList F.U Z (j + 1) = levelList F.U Z j := by
          rw [levelList, hlev, ite_eq_right hlt]
        simp only [hnj, this]
      rw [hnext, heq]
      exact cellReduction_self hP2 hZ0j hn h2
  have hgood : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧
      InClass (√F.U) (c * V.weight (x z) ^ c) (F.net (x z)) := by
    filter_upwards [hF.inClass, hV.one_le_weight] with x h1 h2 z
    exact ⟨h2 z, h1 z⟩
  -- the reductions
  have hred : ∀ j, ∀ᵐ x ∂V.law, ∀ z,
      CellReduction 𝔟.compare (Z j) (Z (j + 1)) (nj (j + 1) (x z)) (nj j (x z)) := by
    intro j
    filter_upwards [hgood] with x hx z
    exact (hcell _ (hx z).1 (hx z).2 j).2.2.2
  -- the levels
  have hlevel : ∀ j, j ≤ N → j ≠ 0 → ∃ T Km : Mat d,
      IsLevel V (cN c N) (⟨Z j, nj j, T, Km⟩ : Level d n S) := by
    intro j hjN hj
    have hN : N ≠ 0 := by omega
    have hcNg : cN c N = g c N := by simp [hcN, hN]
    have hcN1 : 1 ≤ cN c N := hc.trans (hccN c N hc)
    have hmeasj : ∀ a b, Measurable fun s => nj j s a b := by
      intro a b
      have h1 : Measurable fun p : ℕ × CellMap d n => net (levelList F.U Z j) p.1 p.2 a b :=
        measurable_from_prod_countable_right fun k =>
          (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hmeas _ k))
      have h2 : Measurable i := by
        refine Measurable.nat_ceil ?_
        refine Measurable.div_const (Real.measurable_log.comp ?_) _
        exact (hV.measurable_weight.pow_const c).const_mul c
      have h3 : Measurable F.net := Measurable.of_eval fun a =>
        Measurable.of_eval fun b => hF.measurable_net a b
      exact h1.comp (h2.prodMk h3)
    have hclass : ∀ᵐ x ∂V.law, ∀ z,
        InClass (√(Z j)) (cN c N * V.weight (x z) ^ cN c N) (nj j (x z)) := by
      filter_upwards [hgood] with x hx z
      obtain ⟨hH, hs⟩ := hx z
      set H := V.weight (x z) with hHdef
      have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
      have hB : 1 ≤ c * H ^ c := one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hH hc0)
      set k := (levelList F.U Z j).length with hk
      have hkD' : ck k ≤ D N := hkD k N ((hspec j).2.2.trans hjN)
      have h2i : (1 : ℝ) ≤ 2 ^ i (x z) := one_le_pow₀ one_le_two
      have hbound : ck k * ((2 : ℝ) ^ i (x z)) ^ ck k ≤ cN c N * H ^ cN c N := by
        have h1 : ((2 : ℝ) ^ i (x z)) ^ ck k ≤ (2 * c) ^ D N * H ^ (c * D N) := by
          refine (Real.rpow_le_rpow_of_exponent_le h2i hkD').trans ?_
          rw [Real.rpow_mul hH0, ← Real.mul_rpow (by linarith only [hc])
            (Real.rpow_nonneg hH0 _), mul_assoc]
          exact Real.rpow_le_rpow (zero_le_one.trans h2i) (two_pow_ceil_logb hB).2
            (zero_le_one.trans (hD1 N))
        rw [hcNg]
        calc ck k * ((2 : ℝ) ^ i (x z)) ^ ck k
            ≤ D N * ((2 * c) ^ D N * H ^ (c * D N)) :=
              mul_le_mul hkD' h1 (Real.rpow_nonneg (zero_le_one.trans h2i) _)
                (zero_le_one.trans (hD1 N))
          _ = D N * (2 * c) ^ D N * H ^ (c * D N) := by ring
          _ ≤ g c N * H ^ g c N :=
              mul_le_mul (le_add_of_nonneg_right
                  (mul_nonneg hc0 (zero_le_one.trans (hD1 N))))
                (Real.rpow_le_rpow_of_exponent_le hH
                  (le_add_of_nonneg_left (hgpow c N hc)))
                (Real.rpow_nonneg hH0 _)
                (zero_le_one.trans (hc.trans (hcg c N hc)))
      exact inClass_mono (Real.sqrt_pos.2 (zero_lt_one.trans_le (hZ1 j)))
        (mul_pos (zero_lt_one.trans_le (hck k))
          (Real.rpow_pos_of_pos (zero_lt_one.trans_le h2i) _)) hbound (hcell _ hH hs j).1
    have hrate : ∃ κ : ℝ, ∀ᵐ x ∂V.law, ∀ z a, nj j (x z) a a ≤ κ := by
      obtain ⟨κ, hκ⟩ := hF.rate_bounded
      set M : ℝ := 𝔟.compare * √F.U with hM
      have hM0 : 0 ≤ M := mul_nonneg (zero_le_two.trans hP2) (Real.sqrt_nonneg _)
      have hstep : ∀ k, ∀ᵐ x ∂V.law, ∀ z a, nj k (x z) a a ≤ M ^ k * max κ 0 := by
        intro k
        induction k with
        | zero =>
          filter_upwards [hκ] with x hx z a
          rw [hnj0, pow_zero, one_mul]
          exact (hx z a).trans (le_max_left _ _)
        | succ k ih =>
          filter_upwards [ih, hred k, hgood] with x h1 h2 h3 z a
          have hn := (hcell _ (h3 z).1 (h3 z).2 k).2.1
          have h4 := ((h2 z).energy_le (Pi.single a 1)).1
          rw [energy_single, energy_single] at h4
          have hZk : Z k ≤ F.U := hZ0 ▸ hZa (Nat.zero_le k)
          have hsq : √(Z k / Z (k + 1)) ≤ √F.U := by
            refine Real.sqrt_le_sqrt ((div_le_iff₀ (zero_lt_one.trans_le (hZ1 _))).2 ?_)
            exact hZk.trans (le_mul_of_one_le_right (zero_le_one.trans hF.one_le) (hZ1 _))
          have h5 : 0 ≤ nj k (x z) a a := energy_single (nj k (x z)) a ▸ hn.energy_nonneg _
          calc nj (k + 1) (x z) a a ≤ 𝔟.compare * √(Z k / Z (k + 1)) * nj k (x z) a a := h4
            _ ≤ M * (M ^ k * max κ 0) := mul_le_mul
                (mul_le_mul_of_nonneg_left hsq (zero_le_two.trans hP2)) (h1 z a) h5 hM0
            _ = M ^ (k + 1) * max κ 0 := by ring
      exact ⟨_, hstep j⟩
    exact exists_isLevel levelEnvironment (startSolutions_of hlim EnvironmentTranspose.proof)
      MeanPrice.proof hd hcN1 hn hK hV (⟨Z j, nj j, F.T, F.Km⟩ : Level d n S) (hZ1 j) hmeasj
      hclass hrate
  have hex : ∀ j, ∃ G : Level d n S, (j ≤ N → G.U = Z j ∧ G.net = nj j ∧ IsLevel V (cN c N) G) ∧
      (j = 0 → G = F) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      refine ⟨F, fun _ => ⟨hZ0.symm, (funext hnj0).symm, ?_⟩, fun _ => rfl⟩
      refine ⟨hF.one_le, hF.measurable_net, ?_, hF.rate_bounded, hF.isMeanMatrix⟩
      filter_upwards [hgood] with x hx z
      have hH := (hx z).1
      refine inClass_mono (Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le))
        (mul_pos (zero_lt_one.trans_le hc) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _))
        (mul_rpow_self_mono hc0 (hccN c N hc) hH) (hx z).2
    by_cases hjN : j ≤ N
    · obtain ⟨T, Km, h⟩ := hlevel j hjN hj
      exact ⟨_, fun _ => ⟨rfl, rfl, h⟩, fun h => absurd h hj⟩
    · exact ⟨F, fun h => absurd h hjN, fun h => absurd h hj⟩
  choose G hG hG0 using hex
  refine ⟨G, hG0 0 rfl, fun j hj => ⟨(hG j hj).1, (hG j hj).2.2⟩, fun j hj => ?_⟩
  obtain ⟨hU, hn, -⟩ := hG j hj.le
  obtain ⟨hU', hn', -⟩ := hG (j + 1) hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU, hU']
    exact hZa (Nat.le_succ j)
  · filter_upwards [hred j] with x hx z f
    rw [hU, hn, hU', hn']
    exact (hx z).energy_le f
  · filter_upwards [hred j] with x hx z v f
    rw [hU, hn, hU', hn']
    exact (hx z).pairing_le v f
  · filter_upwards [hred j] with x hx z f h hh
    rw [hU, hn, hU', hn']
    exact (hx z).price_le f h hh

end HDHC
