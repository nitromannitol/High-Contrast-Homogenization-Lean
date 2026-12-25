module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The pairing with a function of a record

Helpers for node (6.4): if `h` is measurable with respect to `𝒢` and equal to `m z` with `m ≥ 0`,
then `|E h G| ≤ (E m z²)^{1/2} (E m E[G|𝒢]²)^{1/2}`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

theorem enorm_integral_mul_le_condExp {Ω : Type*} {mG m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hmG : mG ≤ m0) {h G m z : Ω → ℝ} (hh : StronglyMeasurable[mG] h)
    (hG : Integrable G μ) (hhG : Integrable (h * G) μ) (hm : Measurable m) (hz : Measurable z)
    (hm0 : ∀ᵐ q ∂μ, 0 ≤ m q) (hheq : h =ᵐ[μ] fun q => m q * z q) :
    ‖∫ q, h q * G q ∂μ‖ₑ ≤
      (∫⁻ q, ENNReal.ofReal (m q * z q ^ 2) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ q, ENNReal.ofReal (m q * (μ[G | mG]) q ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  set C : Ω → ℝ := μ[G | mG] with hC
  have hCm : Measurable C := (stronglyMeasurable_condExp.mono hmG).measurable
  have h1 : ∫ q, h q * G q ∂μ = ∫ q, h q * C q ∂μ := by
    have h2 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (f := h) (g := G) hh hhG hG
    calc ∫ q, h q * G q ∂μ = ∫ q, (μ[h * G | mG]) q ∂μ := (integral_condExp hmG).symm
      _ = ∫ q, h q * C q ∂μ := integral_congr_ae h2
  rw [h1]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  set u : Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (√(m q) * |z q|) with hu
  set v : Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (√(m q) * |C q|) with hv
  have hum : Measurable u := (hm.sqrt.mul hz.norm).ennreal_ofReal
  have hvm : Measurable v := (hm.sqrt.mul hCm.norm).ennreal_ofReal
  have h3 : ∀ᵐ q ∂μ, ‖h q * C q‖ₑ = (u * v) q := by
    filter_upwards [hheq, hm0] with q hq h0
    rw [hq, Pi.mul_apply, hu, hv]
    simp only []
    rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs, abs_mul, abs_mul,
      abs_of_nonneg h0]
    congr 1
    have h4 := Real.mul_self_sqrt h0
    linear_combination (-|z q| * |C q|) * h4
  rw [lintegral_congr_ae h3]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hum.aemeasurable
    hvm.aemeasurable).trans (le_of_eq ?_)
  have h5 : ∀ (w : Ω → ℝ), ∫⁻ q, ENNReal.ofReal (√(m q) * |w q|) ^ (2 : ℝ) ∂μ =
      ∫⁻ q, ENNReal.ofReal (m q * w q ^ 2) ∂μ := fun w => by
    refine lintegral_congr_ae ?_
    filter_upwards [hm0] with q h0
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt h0, sq_abs]
  rw [hu, hv, h5, h5]

/-- Cauchy-Schwarz over a finite set with weights. -/
theorem sum_enorm_mul_le {ι : Type*} (Y : Finset ι) (r : ι → ℝ) (A B : ι → ℝ≥0∞) :
    ∑ y ∈ Y, ‖r y‖ₑ * (A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ)) ≤
      (∑ y ∈ Y, ENNReal.ofReal (r y ^ 2) * A y) ^ (1 / 2 : ℝ) *
        (∑ y ∈ Y, B y) ^ (1 / 2 : ℝ) := by
  have h1 : ∑ y ∈ Y, ‖r y‖ₑ * (A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ)) =
      ∑ y ∈ Y, (‖r y‖ₑ * A y ^ (1 / 2 : ℝ)) * B y ^ (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [h1]
  refine (ENNReal.inner_le_Lp_mul_Lq Y _ _ Real.HolderConjugate.two_two).trans (le_of_eq ?_)
  have h2 : ∀ w : ℝ≥0∞, (w ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w := fun w => by
    rw [← ENNReal.rpow_mul]
    norm_num
  congr 2
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), h2,
      Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · exact Finset.sum_congr rfl fun y _ => h2 _

end HDHC.W8
