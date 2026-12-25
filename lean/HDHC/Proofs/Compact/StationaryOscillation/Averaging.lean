module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.Scalar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Averaging, weights and centering

Probabilistic facts for `StationaryOscillation.Stmt`: the average over a cube of a stationary family
with an exceptional event, the insertion of a weight with a small loss, and the mean of a difference
of two translates.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.CompactK10

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `G k` have the same mean, their sum is bounded off an exceptional event, and each has a
`3/2`-moment. -/
theorem average_le {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty) {G Z : ι → Ω → ℝ≥0∞}
    (hG : ∀ k, Measurable (G k)) (hZ : ∀ k, Measurable (Z k)) {I N : ℝ≥0∞}
    (hinv : ∀ k ∈ Q, ∫⁻ x, G k x ∂μ = I) (hGZ : ∀ k ∈ Q, ∀ᵐ x ∂μ, G k x ≤ Z k x)
    (hN : ∀ k ∈ Q, lqNorm (3 / 2) (Z k) μ ≤ N) {bad : Set Ω} {W : Ω → ℝ≥0∞}
    (hgood : ∀ᵐ x ∂μ, x ∉ bad → ∑ k ∈ Q, G k x ≤ W x) :
    I ≤ (∫⁻ x, W x ∂μ) / Q.card + μ bad ^ (1 / 3 : ℝ) * N := by
  set B := toMeasurable μ bad with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  set c : ℝ≥0∞ := (Q.card : ℝ≥0∞) with hc
  have hc0 : c ≠ 0 := by simpa [hc] using hQ.ne_empty
  have hct : c ≠ ∞ := ENNReal.natCast_ne_top _
  have h1 : c * I = ∫⁻ x, ∑ k ∈ Q, G k x ∂μ := by
    rw [lintegral_finsetSum _ fun k _ => hG k, Finset.sum_congr rfl hinv, Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∀ᵐ x ∂μ, ∑ k ∈ Q, G k x ≤ W x + B.indicator (fun x => ∑ k ∈ Q, Z k x) x := by
    filter_upwards [hgood, (eventually_all_finset Q).2 hGZ] with x hx hx'
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h]
      exact (Finset.sum_le_sum hx').trans le_add_self
    · rw [Set.indicator_of_notMem h, add_zero]
      exact hx fun hb => h (subset_toMeasurable _ _ hb)
  have h3 : ∀ k ∈ Q, ∫⁻ x, B.indicator (Z k) x ∂μ ≤ μ bad ^ (1 / 3 : ℝ) * N := by
    intro k hk
    have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (f := B.indicator fun _ => 1) (g := Z k) (aemeasurable_const.indicator hBm)
      (hZ k).aemeasurable
    have h5 : ∫⁻ x, B.indicator (Z k) x ∂μ =
        ∫⁻ x, ((B.indicator fun _ => (1 : ℝ≥0∞)) * Z k) x ∂μ := by
      refine lintegral_congr fun x => ?_
      by_cases h : x ∈ B <;> simp [h]
    have h6 : ∫⁻ x, (B.indicator fun _ => (1 : ℝ≥0∞)) x ^ (3 : ℝ) ∂μ = μ bad := by
      have h7 : (fun x => (B.indicator fun _ => (1 : ℝ≥0∞)) x ^ (3 : ℝ)) = B.indicator 1 := by
        funext x
        by_cases h : x ∈ B <;> simp [h]
      rw [h7, lintegral_indicator_one hBm, hB, measure_toMeasurable]
    rw [h5]
    refine h4.trans ?_
    rw [h6]
    exact mul_le_mul_right (hN k hk) _
  have h8 : c * I ≤ (∫⁻ x, W x ∂μ) + c * (μ bad ^ (1 / 3 : ℝ) * N) := by
    rw [h1]
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_add_right _ ((Finset.measurable_sum Q fun k _ => hZ k).indicator hBm)]
    refine add_le_add le_rfl ?_
    have h9 : (fun x => B.indicator (fun x => ∑ k ∈ Q, Z k x) x) =
        fun x => ∑ k ∈ Q, B.indicator (Z k) x := by
      funext x
      by_cases h : x ∈ B <;> simp [h]
    rw [h9, lintegral_finsetSum _ fun k _ => (hZ k).indicator hBm]
    refine (Finset.sum_le_sum h3).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h10 : I = c * I / c := by
    rw [mul_comm, ENNReal.mul_div_cancel_right hc0 hct]
  rw [h10]
  refine (ENNReal.div_le_div_right h8 c).trans_eq ?_
  rw [ENNReal.add_div, mul_comm c, ENNReal.mul_div_cancel_right hc0 hct]

/-- A weight is inserted at the price of the power `T^{s(p-1)/(p(s-1))}` of the higher moment. -/
theorem lintegral_weight_interp {h Y : Ω → ℝ≥0∞} (hh : Measurable h) (hY : Measurable Y)
    {s p : ℝ} (hp : 1 < p) (hps : p < s) {B T : ℝ≥0∞} (hY1 : ∫⁻ x, Y x ∂μ ≤ B)
    (hYs : lqNorm s Y μ ≤ T * B) :
    ∫⁻ x, h x * Y x ∂μ ≤
      lqNorm (p / (p - 1)) h μ * (T ^ (s * (p - 1) / (p * (s - 1))) * B) := by
  have hp0 : 0 < p := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hh.aemeasurable hY.aemeasurable
  simp only [Pi.mul_apply] at h1
  refine h1.trans (mul_le_mul_right ?_ _)
  set a : ℝ := (s - p) / (s - 1) with ha
  set b : ℝ := (p - 1) / (s - 1) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hs1.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hs1.le
  have hab : a + b = 1 := by
    rw [ha, hb, ← add_div, div_eq_one_iff_eq hs1.ne']
    ring
  have hasb : a + s * b = p := by
    rw [ha, hb]
    field_simp
    ring
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := Y) (g := fun x => Y x ^ s)
    hY.aemeasurable (hY.pow_const s).aemeasurable ha0 hb0 hab
  have h3 : ∀ x, Y x ^ a * (Y x ^ s) ^ b = Y x ^ p := by
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ ha0 (mul_nonneg hs0.le hb0), hasb]
  simp only [h3] at h2
  have h4 : ∫⁻ x, Y x ^ s ∂μ ≤ (T * B) ^ s := by
    have h5 := ENNReal.rpow_le_rpow hYs hs0.le
    rwa [lqNorm, one_div, ENNReal.rpow_inv_rpow hs0.ne'] at h5
  have h6 : ∫⁻ x, Y x ^ p ∂μ ≤ T ^ (s * b) * B ^ p := by
    refine h2.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hY1 ha0)
      (ENNReal.rpow_le_rpow h4 hb0)).trans_eq ?_)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hs0.le hb0),
      mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha0 (mul_nonneg hs0.le hb0), hasb]
  have h7 := ENNReal.rpow_le_rpow h6 (inv_nonneg.2 hp0.le)
  rw [one_div]
  refine h7.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ENNReal.rpow_rpow_inv hp0.ne',
    ← ENNReal.rpow_mul]
  congr 2
  rw [hb]
  field_simp

/-- A difference of the translates of a variable has mean zero if it is integrable. -/
theorem integral_comp_sub_self [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {Y : Ω → ℝ} (hY : Measurable Y)
    (hi : Integrable (fun x => Y (T x) - Y x) μ) : ∫ x, (Y (T x) - Y x) ∂μ = 0 := by
  set tr : ℕ → ℝ → ℝ := fun n a => max (-(n : ℝ)) (min a n) with htr
  have htrm : ∀ n, Measurable (tr n) := fun n =>
    measurable_const.max (measurable_id.min measurable_const)
  have htrb : ∀ n a, ‖tr n a‖ ≤ n := by
    intro n a
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩
  have hlip : ∀ n a b, |tr n a - tr n b| ≤ |a - b| := by
    intro n a b
    simp only [htr]
    have h1 := abs_max_sub_max_le_max (-(n : ℝ)) (min a n) (-(n : ℝ)) (min b n)
    have h2 := abs_min_sub_min_le_max a n b n
    refine h1.trans (max_le (by simp) (h2.trans (max_le le_rfl (by simp))))
  have hlim : ∀ a : ℝ, Tendsto (fun n => tr n a) atTop (𝓝 a) := by
    intro a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|a|⌉₊] with n hn
    have h1 : |a| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    have h2 := abs_le.1 h1
    simp only [htr, min_eq_left h2.2, max_eq_right h2.1]
  have h0 : ∀ n, ∫ x, (tr n (Y (T x)) - tr n (Y x)) ∂μ = 0 := by
    intro n
    have h1 : Integrable (fun x => tr n (Y x)) μ :=
      Integrable.of_bound ((htrm n).comp hY).aestronglyMeasurable n
        (Eventually.of_forall fun x => htrb n _)
    have h2 : Integrable (fun x => tr n (Y (T x))) μ :=
      Integrable.of_bound ((htrm n).comp (hY.comp hT.measurable)).aestronglyMeasurable n
        (Eventually.of_forall fun x => htrb n _)
    have h3 : ∫ x, tr n (Y (T x)) ∂μ = ∫ x, tr n (Y x) ∂μ := by
      have h4 := integral_map (μ := μ) hT.measurable.aemeasurable
        (f := fun x => tr n (Y x)) (by
          rw [hT.map_eq]
          exact ((htrm n).comp hY).aestronglyMeasurable)
      rw [hT.map_eq] at h4
      exact h4.symm
    rw [integral_sub h2 h1, h3, sub_self]
  have h1 := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => tr n (Y (T x)) - tr n (Y x)) (f := fun x => Y (T x) - Y x)
    (fun x => |Y (T x) - Y x|)
    (fun n => (((htrm n).comp (hY.comp hT.measurable)).sub
      ((htrm n).comp hY)).aestronglyMeasurable)
    hi.abs
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hlip n _ _)
    (Eventually.of_forall fun x => (hlim _).sub (hlim _))
  simp only [h0] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- If `X` has mean `c`, centering at `c` does not increase the second moment. -/
theorem lintegral_sq_sub_le [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {c : ℝ}
    (h2 : ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ ≠ ∞) (hc : ∫ x, X x ∂μ = c) :
    ∫⁻ x, ENNReal.ofReal ((X x - c) ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ := by
  have hs : Integrable (fun x => X x ^ 2) μ := by
    refine ⟨(hX.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact h2.lt_top
  have h1 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 hs
  have hi : Integrable X μ := h1.integrable one_le_two
  have h3 : Integrable (fun x => (X x - c) ^ 2) μ := (h1.sub (memLp_const c)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ∫ x, (X x - c) ^ 2 ∂μ = (∫ x, X x ^ 2 ∂μ) - c ^ 2 := by
    have h5 : ∀ x, (X x - c) ^ 2 = X x ^ 2 - (2 * c) * X x + c ^ 2 := fun x => by ring
    have h6 : Integrable (fun x => (2 * c) * X x) μ := hi.const_mul _
    have h7 : Integrable (fun x => X x ^ 2 - (2 * c) * X x) μ := hs.sub h6
    simp only [h5]
    rw [integral_add h7 (integrable_const _), integral_sub hs h6,
      integral_const_mul, hc, integral_const, probReal_univ, one_smul]
    ring
  rw [h4]
  exact sub_le_self _ (sq_nonneg _)

end HDHC.CompactK10
