module

public import HDHC.Statements.Compact.EllipsoidStartSet
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EllipsoidStartSet.Arith
import HDHC.Proofs.Compact.EllipsoidStartSet.Average
import HDHC.Proofs.Compact.EllipsoidStartSet.Far
import HDHC.Proofs.Compact.EllipsoidStartSet.Large
import HDHC.Proofs.Compact.EllipsoidStartSet.Sample
import HDHC.Proofs.Compact.LocalMeasurement
import HDHC.Proofs.Compact.LocalMeasurement.Skew
import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The hypothesis (6.5) for data in an ellipsoid

The target `EllipsoidStartSet.Stmt`, node C17b. The set of starts is an ellipsoid of radius
`(2K)^{C'} t^δ √(t/U)`. For small times the sum over the other contacts is bounded by the total
cost. For large times C17a is used with the loss `δ/8` on `I` nested boxes about each far cell, `I`
large with `N'`.

The input C17a is `LocalMeasurement`; `LimitVoltage` gives the bounds of `A_U`.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC

open K11 C17b in
/-- C17b: (6.5) for data supported in an ellipsoid. -/
theorem EllipsoidStartSet.proof : EllipsoidStartSet.Stmt := by
  have hlim : LimitVoltage.Stmt := LimitVoltage.proof
  have hC : LocalMeasurement.Stmt := LocalMeasurement.proof
  intro d 𝔟 E₀ β e m₀ hd h2000 hth hshape hm₀ hCB c E hc hE s A b prof hA hb
  have hd1 : 1 ≤ d := by omega
  have hcmp1 : 1 ≤ 𝔟.compare := le_trans (by norm_num) h2000
  obtain ⟨κ, hκ0, hκ⟩ := exists_mean_bounds hlim d 𝔟 hd hcmp1 c hc
  choose G17 hG170 hG17 using fun δ : {δ : ℝ // 0 < δ} =>
    hC d 𝔟 E₀ β e m₀ hd h2000 hth hshape hm₀ hCB c E hc hE s A (δ.1 / 8) hA
      (by have := δ.2; positivity)
  choose C17 hC170 hC17 using hG17
  set b' : ℝ := b + κ / 2 + 1 with hb'
  have hb'0 : 0 ≤ b' := by linarith only [hb, hκ0, hb']
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set p11 : ℝ := max (prof 1 1) 0 with hp11
  set p21 : ℝ := max (prof 2 1) 0 with hp21
  have hp110 : 0 ≤ p11 := le_max_right _ _
  have hp210 : 0 ≤ p21 := le_max_right _ _
  -- the constants of one loss `δ` and one `N'`
  set C' : {δ : ℝ // 0 < δ} → ℝ := fun δ => κ / 2 + b + G17 δ + 6 * d ^ 2 + 3 with hC'
  have hC'0 : ∀ δ, 0 ≤ C' δ := fun δ => by
    have h1 := hG170 δ
    simp only [hC']
    positivity
  set It : ℝ → {δ : ℝ // 0 < δ} → ℕ := fun q δ =>
    ⌈8 * (max q 1 + 3 * d + 1) / (3 * δ.1)⌉₊ with hIt
  set Mt : ℝ → {δ : ℝ // 0 < δ} → ℝ := fun q δ =>
    b' + d ^ 2 + d * It q δ + G17 δ + κ / 2 + 5 with hMt
  have hMt0 : ∀ q δ, 0 ≤ Mt q δ := fun q δ => by
    have h1 := hG170 δ
    simp only [hMt]
    positivity
  have hw0 : ∀ q : ℝ, 0 < 2 * (max q 1 + 1) := fun q => by
    have := le_max_right q (1 : ℝ)
    linarith only [this]
  set C7 : ℝ → {δ : ℝ // 0 < δ} → ℝ := fun q δ =>
    C17 δ (Mt q δ) (2 * (max q 1 + 1)) (hMt0 q δ) (hw0 q) with hC7
  have hC70 : ∀ q δ, 0 ≤ C7 q δ := fun q δ => hC170 _ _ _ _ _
  set Ts : ℝ → {δ : ℝ // 0 < δ} → ℝ := fun q δ => C' δ + κ / 2 + 2 * d * It q δ / δ.1 with hTs
  have hTs0 : ∀ q δ, 0 ≤ Ts q δ := fun q δ => by
    have h1 := hC'0 δ
    have h2 := δ.2
    simp only [hTs]
    positivity
  set Es : ℝ → {δ : ℝ // 0 < δ} → ℝ := fun q δ => p11 + Ts q δ * (max q 1 + 1) with hEs
  set El : ℝ → {δ : ℝ // 0 < δ} → ℝ := fun q δ =>
    4 * d + b' * d + 2 + C7 q δ * It q δ + p11 + C7 q δ + p21 + 2 with hEl
  have hEs0 : ∀ q δ, 0 ≤ Es q δ := fun q δ => by
    have h1 := hTs0 q δ
    have h2 := (hw0 q).le
    simp only [hEs]
    exact add_nonneg hp110 (mul_nonneg h1 (by linarith only [h2]))
  have hEl0 : ∀ q δ, 0 ≤ El q δ := fun q δ => by
    have h1 := hC70 q δ
    simp only [hEl]
    positivity
  set prof' : ℝ → ℝ → ℝ := fun q δ =>
    max (prof q δ) (if h : 0 < δ then C' ⟨δ, h⟩ + Es q ⟨δ, h⟩ + El q ⟨δ, h⟩ else 0) with hprof'
  refine ⟨b', prof', by linarith only [hκ0, hb'], fun q δ => le_max_left _ _,
    fun n S _ _ V K hn hK F m κ₀ t hIM hUt htime 𝓦 h𝓦 p x₀ B a c' lo hi => ?_⟩
  dsimp only
  intro hvs hsupp
  -- one environment
  set Λ : ℝ := 2 * K with hΛ
  have hΛ2 : 2 ≤ Λ := by linarith only [hK, hΛ]
  have hΛ0 : 0 < Λ := by linarith only [hΛ2]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ2]
  have hU1 : 1 ≤ F.U := hIM.level.one_le
  have hU0 : 0 < F.U := zero_lt_one.trans_le hU1
  have ht1 : 1 ≤ t := hU1.trans hUt
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hLp : ∀ p q : ℝ, p ≤ q → Λ ^ p ≤ Λ ^ q := fun p q h =>
    Real.rpow_le_rpow_of_exponent_le hΛ1 h
  have hLpos : ∀ p : ℝ, 0 < Λ ^ p := fun p => Real.rpow_pos_of_pos hΛ0 p
  have hL1 : ∀ p : ℝ, 0 ≤ p → 1 ≤ Λ ^ p := fun p hp => Real.one_le_rpow hΛ1 hp
  have hLadd : ∀ p q : ℝ, Λ ^ p * Λ ^ q = Λ ^ (p + q) := fun p q => (Real.rpow_add hΛ0 p q).symm
  have hnat : ∀ k : ℕ, (2 : ℝ) ^ k ≤ Λ ^ (k : ℝ) := fun k => by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ zero_le_two hΛ2 _
  have hnat' : ∀ k : ℕ, (k : ℝ) ≤ Λ ^ (k : ℝ) := fun k =>
    le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (hnat k)
  -- the mean matrices
  have hbounds := (hκ n S V K hK hIM.cellEnv F hIM.level).1
  have hframe : IsFrameBound F (Λ ^ (κ / 2)) :=
    isFrameBound hIM.level hΛ1 hκ0 fun a => by
      have h1 := hbounds a
      rwa [← hΛ] at h1
  set k : ℝ := Λ ^ (κ / 2) with hk
  have hk1 : 1 ≤ k := hframe.one_le
  have hk0 : 0 ≤ k := zero_le_one.trans hk1
  have hAsym : F.Aᵀ = F.A := transpose_A F
  have hAu : IsUnit F.A.det := isUnit_det_A hIM.level
  have hAup : ∀ u : Vec d, elen (F.A *ᵥ u) ≤ k * √F.U * elen u := by
    intro u
    have h1 := (hbounds u).2.1
    rw [← hΛ] at h1
    rw [← elen_A_sq hIM.level, ← elen_sq] at h1
    refine (pow_le_pow_iff_left₀ (elen_nonneg _) (mul_nonneg (mul_nonneg hk0
      (Real.sqrt_nonneg _)) (elen_nonneg _)) two_ne_zero).1 (h1.trans_eq ?_)
    have h2 : k ^ 2 = Λ ^ κ := by
      rw [hk, ← Real.rpow_natCast (Λ ^ (κ / 2)) 2, ← Real.rpow_mul hΛ0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hU0.le, h2]
  have hsU : 0 < √F.U := Real.sqrt_pos.2 hU0
  set Lpn : ℝ := √(vecNormSq (F.A *ᵥ p)) / √F.U with hLpn
  have hLpeq : Lpn = elen (F.A *ᵥ p) / √F.U := by rw [hLpn, ← elen_eq_sqrt]
  have hLp0 : 0 ≤ Lpn := div_nonneg (Real.sqrt_nonneg _) hsU.le
  -- the first conclusion
  have hfirst : Λ ^ (-b') * √(vecNormSq p) / √F.U ≤ Lpn := by
    rw [hLpeq, ← elen_eq_sqrt]
    refine div_le_div_of_nonneg_right ?_ hsU.le
    have h1 : elen p ≤ k * elen (F.A *ᵥ p) := by
      have h2 := hframe.inv (F.A *ᵥ p)
      rwa [mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec] at h2
    have h3 : k ≤ Λ ^ b' := hLp _ _ (by linarith only [hb, hb'])
    have h4 := h1.trans (mul_le_mul_of_nonneg_right h3 (elen_nonneg _))
    rw [Real.rpow_neg hΛ0.le, inv_mul_le_iff₀ (hLpos _)]
    exact h4
  refine ⟨hfirst, fun δ' hδ0 hδ4 => ?_⟩
  set δs : {δ : ℝ // 0 < δ} := ⟨δ', hδ0⟩ with hδs
  -- the set of starts
  set a0 : ℝ := √(t / F.U) with ha0
  have ha01 : 1 ≤ a0 := by
    rw [ha0, Real.one_le_sqrt, one_le_div hU0]
    exact hUt
  have ha00 : 0 ≤ a0 := Real.sqrt_nonneg _
  have ha0U : a0 * √F.U = √t := by
    rw [ha0, Real.sqrt_div' _ hU0.le, div_mul_cancel₀ _ hsU.ne']
  set R0 : ℝ := Λ ^ C' δs * t ^ δ' * a0 with hR0
  have hR00 : 0 < R0 := mul_pos (mul_pos (hLpos _) (Real.rpow_pos_of_pos ht0 _))
    (zero_lt_one.trans_le ha01)
  set D : Set (Contact d n) := {y | (∃ w : Vec d, vecNormSq w < 1 ∧
    y.point = x₀ + (R0 • F.A) *ᵥ w) ∧ ‖y.point - x₀‖ ≤ Λ ^ b' * t ^ 2} with hD
  have helen1 : ∀ w : Vec d, vecNormSq w < 1 → elen w ≤ 1 := by
    intro w hw
    have h1 : elen w ^ 2 < 1 := by rwa [elen_sq]
    nlinarith only [h1, elen_nonneg w]
  have htpow : t ^ δ' * √t = t ^ (1 / 2 + δ') := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, add_comm]
  refine ⟨D, fun y hy => ⟨hy.2, ?_⟩, fun N' hN' => ?_⟩
  · obtain ⟨⟨w, hw, hyw⟩, -⟩ := hy
    have h1 : vecDot p (y.point - x₀) = R0 * ((F.A *ᵥ p) ⬝ᵥ w) := by
      rw [hyw, add_sub_cancel_left, vecDot_eq_dotProduct, smul_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hAsym]
    have h2 : |(F.A *ᵥ p) ⬝ᵥ w| ≤ elen (F.A *ᵥ p) := by
      refine (abs_dotProduct_le_elen _ _).trans ?_
      exact mul_le_of_le_one_right (elen_nonneg _) (helen1 w hw)
    have h3 : R0 * elen (F.A *ᵥ p) = Λ ^ C' δs * t ^ (1 / 2 + δ') * Lpn := by
      rw [hR0, hLpeq, ← htpow, ← ha0U]
      field_simp
    rw [h1, abs_mul, abs_of_pos hR00]
    refine (mul_le_mul_of_nonneg_left h2 hR00.le).trans (h3.le.trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hLp _ _ ?_)
      (Real.rpow_nonneg ht0.le _)) hLp0
    refine le_trans ?_ (le_max_right _ _)
    rw [dite_eq_left hδ0]
    have h4 := hEs0 1 δs
    have h5 := hEl0 1 δs
    linarith only [h4, h5]
  -- the bound of the sum
  have hmax : max N' 1 = N' := max_eq_left hN'
  have henv : 𝓦.IsEnvironment s K F.U ∧ 𝓦.law = V.law ∧ 𝓦.mass = m ∧
      ((fun x z => (𝓦.field x z)ᵀ) ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
        Set (Sample d S → (Fin d → ℤ) → CellMap d n))) := by
    rcases h𝓦 with h | h
    · subst h
      exact ⟨hIM.environment, rfl, rfl, Or.inr rfl⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨(EnvironmentTranspose.proof d n s S _ K F.U hIM.environment).1, rfl, rfl,
        Or.inl ?_⟩
      funext x z
      exact transpose_transpose _
  obtain ⟨hEnv, hlaw, hmass, h𝓐⟩ := henv
  set o : Observation d := Observation.flux a c' with ho
  set f : {y : Contact d n // y ∉ D ∧ ‖y.point - x₀‖ ≤ Λ ^ b' * t ^ 3} → Sample d S → ℝ≥0∞ :=
    fun y x => ENNReal.ofReal (t⁻¹ * 𝓦.mass x y.1 * 𝓦.adjoint F.U t o x y.1 ^ 2) with hf
  set T : Sample d S → ℝ≥0∞ := fun x => 𝓦.totalCost F.U t o x with hT
  change ∑' y, ∫⁻ x, f y x ∂𝓦.law ≤ ENNReal.ofReal (Λ ^ prof' N' δ' * t ^ (-N') * B)
  have hB := hvs.pos
  have hT1 : ∫⁻ x, T x ∂𝓦.law ≤ ENNReal.ofReal (Λ ^ p11 * t * B) := by
    have h1 := hvs.profile 1 1 le_rfl one_pos
    have h2 : lqNorm 1 T 𝓦.law = ∫⁻ x, T x ∂𝓦.law := by
      simp [lqNorm]
    rw [← h2]
    refine h1.trans ?_
    rw [lossFactor, ← hΛ, ← ENNReal.ofReal_mul (mul_nonneg (hLpos _).le
      (Real.rpow_nonneg ht0.le _)), Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hLp _ _ (le_max_left _ _)) ht0.le) hB.le)
  have hT2 : lqNorm 2 T 𝓦.law ≤ ENNReal.ofReal (Λ ^ p21 * t * B) := by
    have h1 := hvs.profile 2 1 one_le_two one_pos
    refine h1.trans ?_
    rw [lossFactor, ← hΛ, ← ENNReal.ofReal_mul (mul_nonneg (hLpos _).le
      (Real.rpow_nonneg ht0.le _)), Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hLp _ _ (le_max_left _ _)) ht0.le) hB.le)
  have hprofle : C' δs + Es N' δs + El N' δs ≤ prof' N' δ' := by
    refine le_trans ?_ (le_max_right _ _)
    rw [dite_eq_left hδ0]
  have hfinal : ∀ X : ℝ, X ≤ Es N' δs ∨ X ≤ El N' δs →
      ENNReal.ofReal (Λ ^ X * t ^ (-N') * B) ≤
        ENNReal.ofReal (Λ ^ prof' N' δ' * t ^ (-N') * B) := by
    intro X hX
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hLp _ _ (le_trans ?_ hprofle)) (Real.rpow_nonneg ht0.le _)) hB.le)
    have h1 := hC'0 δs
    have h2 := hEs0 N' δs
    have h3 := hEl0 N' δs
    rcases hX with h | h <;> linarith only [h, h1, h2, h3]
  set I : ℕ := It N' δs with hI
  set Th : ℝ := Ts N' δs with hTh
  by_cases hsmall : t < Λ ^ Th
  -- small times
  · have hfT : ∀ᵐ x ∂𝓦.law, ∑' y, f y x ≤ T x :=
      ae_sum_le_totalCost s hU1 hUt hEnv a c' _
    refine (tsum_lintegral_le_lintegral_tsum f).trans ((lintegral_mono_ae hfT).trans
      (hT1.trans ?_))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfinal (Es N' δs) (Or.inl le_rfl))
    refine mul_le_mul_of_nonneg_right ?_ hB.le
    have h1 : t ≤ Λ ^ (Th * (N' + 1)) * t ^ (-N') := by
      have h2 : t ^ (N' + 1) ≤ Λ ^ (Th * (N' + 1)) := by
        rw [Real.rpow_mul hΛ0.le]
        exact Real.rpow_le_rpow ht0.le hsmall.le (by linarith only [hN'])
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le (-N'))
      rwa [← Real.rpow_add ht0, show N' + 1 + -N' = 1 by ring, Real.rpow_one] at h3
    refine (mul_le_mul_of_nonneg_left h1 (hLpos _).le).trans_eq ?_
    rw [← mul_assoc, hLadd, hEs]
    dsimp only
    rw [hmax, ← hTh]
  -- large times
  rw [not_lt] at hsmall
  have hIr : 8 * (N' + 3 * d + 1) / (3 * δ') ≤ (I : ℝ) := by
    have h1 : 8 * (max N' 1 + 3 * d + 1) / (3 * δ') ≤ (I : ℝ) := Nat.le_ceil _
    rwa [hmax] at h1
  have hI1 : N' + 3 * d + 1 ≤ 3 * δ' * I / 8 := by
    rw [div_le_iff₀ (by positivity)] at hIr
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linear_combination hIr
  have hG0 : 0 ≤ G17 δs := hG170 δs
  have hthC : Λ ^ (C' δs + κ / 2) ≤ t := by
    refine le_trans (hLp _ _ ?_) hsmall
    rw [hTh, hTs]
    dsimp only
    have h1 : 0 ≤ 2 * (d : ℝ) * It N' δs / δs.1 := by
      have := δs.2
      positivity
    linarith only [h1]
  have hdI : (d : ℝ) * I ≤ t ^ (δ' / 2) := by
    have h1 : Λ ^ (2 * (d : ℝ) * I / δ') ≤ t := by
      refine le_trans (hLp _ _ ?_) hsmall
      rw [hTh, hTs]
      dsimp only
      have h2 := hC'0 δs
      change 2 * (d : ℝ) * I / δ' ≤ C' δs + κ / 2 + 2 * d * I / δ'
      linarith only [h2, hκ0]
    have h3 := Real.rpow_le_rpow (hLpos _).le h1 (show 0 ≤ δ' / 2 by positivity)
    rw [← Real.rpow_mul hΛ0.le] at h3
    have h4 : 2 * (d : ℝ) * I / δ' * (δ' / 2) = ((d * I : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [h4] at h3
    exact le_trans (by exact_mod_cast hnat' (d * I)) h3
  have hdata : ∀ z, a z ≠ 0 ∨ c' z ≠ 0 →
      elen (F.A⁻¹ *ᵥ (intVec z - x₀)) ≤ Λ ^ b * √(t / F.U) := by
    intro z hz
    obtain ⟨w1, hw1, hzw⟩ := hsupp z hz
    have h1 : intVec z - x₀ = (Λ ^ b * a0) • (F.A *ᵥ w1) := by
      rw [hzw, add_sub_cancel_left, smul_mulVec]
    have h2 : 0 ≤ Λ ^ b * a0 := mul_nonneg (hLpos _).le ha00
    rw [h1, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec, elen_smul,
      abs_of_nonneg h2]
    exact mul_le_of_le_one_right h2 (helen1 w1 hw1)
  -- the eigenbasis
  obtain ⟨O, av, hE⟩ := exists_eigenbasis (psdSqrt_posSemidef F.M)
  change IsEigenbasis F.A O av at hE
  have hav := fun i => one_le_mul_eigenvalue hIM.level hframe hE i
  have havU := eigenvalue_le hE (fun i => (hav i).1) hAup
  -- the bad event
  have hC7v0 : 0 ≤ C7 N' δs := hC70 N' δs
  have hbadp := hC17 δs (Mt N' δs) (2 * (max N' 1 + 1)) (hMt0 N' δs) (hw0 N') n S V K hn hK F m
    κ₀ t hIM hUt htime x₀
  have hkey : t ^ (-(2 * (max N' 1 + 1))) = t ^ (-(2 * (N' + 1))) := by rw [hmax]
  have hbad2 := hbadp.trans_eq (congrArg (fun r => ENNReal.ofReal (Λ ^ C7 N' δs * r)) hkey)
  clear hbadp
  rw [← hlaw] at hbad2
  have hres := large_time hd1 (𝓦 := 𝓦) s (Λ := Λ) (U := F.U) (t := t) hΛ2 hU1 hUt hEnv a c'
    (Finset.Icc lo hi)
    (fun z hz => hvs.supported z fun h => hz (Finset.mem_Icc.2 h))
    hE hAu (κ := κ) (b := b) (G := G17 δs) (δ := δ') (p := N') (B := B) (p11 := p11)
    (p21 := p21) (C7 := C7 N' δs) hκ0 hb hG0 hδ4 hC7v0 hp110 hp210 hB.le hframe.inv hav
    havU (I := I) hI1 (x₀ := x₀) (hdata := hdata)
    (P := fun y => y ∉ D ∧ ‖y.point - x₀‖ ≤ Λ ^ b' * t ^ 3)
    (hP := fun y hy => ⟨hy.2, far_of_not_mem hΛ2 ht1 hd1 hb hκ0 hδ0 hδ4 hG0 hU0 hUt hAu hAup
      (y := y) (x₀ := x₀) (R0 := R0) (I := I) (C := C' δs) (b' := b') (hC := rfl)
      (hR := hR0) (hb'0 := hb'0) (hthC := hthC) (hdI := hdI)
      (hnot := fun hin ht2 => hy.1 ⟨hin, ht2⟩)⟩)
    (M := Mt N' δs) (hM := rfl) (Bad := _) (hbad := hbad2) (hgood := ?_) (hT1 := hT1)
    (hT2 := hT2)
  · refine hres.trans (hfinal _ (Or.inr (le_of_eq ?_)))
    rfl
  intro x hxB r r' y₁ v hr hrr' hsub heq
  have hxg := not_not.1 hxB
  have h1 := hxg (fun x z => (𝓦.field x z)ᵀ) h𝓐 O av r r' y₁ (t ^ (δ' / 2)) v hE
    (Real.one_le_rpow ht1 (by positivity)) hr hrr' hsub (by rw [hmass] at heq; exact heq)
  rw [hmass]
  refine h1.trans (le_of_eq ?_)
  congr 1
  unfold lossFactor
  rw [← hΛ, ← ENNReal.ofReal_mul (mul_nonneg (hLpos _).le (Real.rpow_nonneg ht0.le _))]

end HDHC
