module

public import HDHC.Defs.Walk.Environment

/-!
# A sum of expectations with one bad event

Helper of `EllipsoidStartSet.Stmt` (node C17b). A sum of nonnegative variables that is at most `T`
everywhere and at most `c T` off a bad event: the sum of its expectations is at most `c E T` plus
the contribution of the bad event, by Cauchy-Schwarz. Nothing is assumed about measurability.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.C17b

theorem tsum_lintegral_le_lintegral_tsum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ι → Ω → ℝ≥0∞) : ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (h s).trans (lintegral_mono fun x => ENNReal.sum_le_tsum s)

theorem tsum_lintegral_le_of_bad {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ι → Ω → ℝ≥0∞) (T : Ω → ℝ≥0∞) (Bad : Set Ω) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h1 : ∀ᵐ x ∂μ, ∑' i, f i x ≤ T x) (h2 : ∀ᵐ x ∂μ, x ∉ Bad → ∑' i, f i x ≤ c * T x) :
    ∑' i, ∫⁻ x, f i x ∂μ ≤ c * ∫⁻ x, T x ∂μ + μ Bad ^ (1 / 2 : ℝ) * lqNorm 2 T μ := by
  refine (tsum_lintegral_le_lintegral_tsum f).trans ?_
  obtain ⟨g, hgm, hgF, hgint⟩ := exists_measurable_le_lintegral_eq μ fun x => ∑' i, f i x
  rw [hgint]
  set B := toMeasurable μ Bad with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  set u : Ω → ℝ≥0∞ := fun x => c + B.indicator 1 x with hu
  have hum : Measurable u := measurable_const.add (measurable_one.indicator hBm)
  set h : Ω → ℝ≥0∞ := fun x => g x / u x with hh
  have hhm : Measurable h := hgm.div hum
  have hu0 : ∀ x, u x ≠ 0 := fun x h0 => hc0 (add_eq_zero.1 h0).1
  have hut : ∀ x, u x ≠ ⊤ := by
    intro x
    refine ENNReal.add_ne_top.2 ⟨hc, ne_top_of_le_ne_top ENNReal.one_ne_top ?_⟩
    exact Set.indicator_le_self _ _ _
  have hhT : ∀ᵐ x ∂μ, h x ≤ T x := by
    filter_upwards [h1, h2] with x hx1 hx2
    refine ENNReal.div_le_of_le_mul' ?_
    by_cases hx : x ∈ Bad
    · have h3 : 1 ≤ u x := by
        have h4 : x ∈ B := subset_toMeasurable _ _ hx
        simp only [hu, Set.indicator_of_mem h4, Pi.one_apply]
        exact le_add_self
      exact (hgF x).trans (hx1.trans (le_mul_of_one_le_left' h3))
    · exact (hgF x).trans ((hx2 hx).trans (mul_le_mul' le_self_add le_rfl))
  have hgu : ∀ x, g x = c * h x + B.indicator 1 x * h x := by
    intro x
    rw [← add_mul]
    exact (ENNReal.mul_div_cancel (hu0 x) (hut x)).symm
  rw [lintegral_congr hgu, lintegral_add_left (f := fun x => c * h x) (hhm.const_mul c),
    lintegral_const_mul _ hhm]
  refine add_le_add (mul_le_mul' le_rfl (lintegral_mono_ae hhT)) ?_
  have hi : Measurable (B.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hBm
  have h5 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hi.aemeasurable hhm.aemeasurable
  simp only [Pi.mul_apply] at h5
  refine h5.trans (mul_le_mul' (le_of_eq ?_) ?_)
  · have h6 : ∀ x, B.indicator (1 : Ω → ℝ≥0∞) x ^ (2 : ℝ) = B.indicator 1 x := by
      intro x
      by_cases hx : x ∈ B
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [lintegral_congr h6, lintegral_indicator_one hBm, hB, measure_toMeasurable]
  · unfold lqNorm
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [hhT] with x hx
    exact ENNReal.rpow_le_rpow hx zero_le_two

end HDHC.C17b
