import HDHCPlane.Defs.Kernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The law `μ_r`: integrals and the moment of `s / r`

Shared helper for the kernel statements and for the localization, which integrates `s / r` against
`μ_r`. This moment is not part of `GaussMixture.Stmt`: here `∫ (s / r) μ_r(ds) ≤ 6`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HDHC.Plane.P7

theorem gammaPDFReal_five (τ : ℝ) :
    gammaPDFReal 5 1 τ = (Ioi 0).indicator (fun σ => σ ^ 4 * Real.exp (-σ) / 24) τ := by
  have hΓ : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h4 : τ ^ ((5 : ℝ) - 1) = τ ^ 4 := by
    rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  unfold gammaPDFReal
  rw [h4, hΓ, Real.one_rpow, one_mul]
  rcases lt_trichotomy 0 τ with h | h | h
  · rw [ite_eq_left h.le, indicator_of_mem (mem_Ioi.2 h)]
    ring
  · subst h
    simp
  · rw [ite_eq_right (not_le.2 h), indicator_of_notMem (by simpa using h.le)]

theorem toReal_gammaPDF_five (τ : ℝ) :
    (gammaPDF 5 1 τ).toReal = gammaPDFReal 5 1 τ :=
  ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) one_pos τ)

theorem smul_gammaPDF_five (F : ℝ → ℝ) :
    (fun τ => (gammaPDF 5 1 τ).toReal • F τ) =
      (Ioi 0).indicator fun τ => τ ^ 4 * Real.exp (-τ) / 24 * F τ := by
  funext τ
  rw [toReal_gammaPDF_five, gammaPDFReal_five, smul_eq_mul]
  by_cases h : τ ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

theorem measurable_gammaPDF_five : Measurable (gammaPDF 5 1) :=
  (measurable_gammaPDFReal 5 1).ennreal_ofReal

theorem integral_gamma_five (F : ℝ → ℝ) :
    ∫ τ, F τ ∂(gammaMeasure 5 1) = ∫ τ in Ioi 0, τ ^ 4 * Real.exp (-τ) / 24 * F τ := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul measurable_gammaPDF_five
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul_gammaPDF_five,
    integral_indicator measurableSet_Ioi]

theorem integrable_gamma_five_iff (F : ℝ → ℝ) :
    Integrable F (gammaMeasure 5 1) ↔
      IntegrableOn (fun τ => τ ^ 4 * Real.exp (-τ) / 24 * F τ) (Ioi 0) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' measurable_gammaPDF_five
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul_gammaPDF_five,
    integrable_indicator_iff measurableSet_Ioi]

theorem ae_pos_gamma_five : ∀ᵐ τ ∂(gammaMeasure 5 1), 0 < τ := by
  rw [gammaMeasure, ae_withDensity_iff measurable_gammaPDF_five]
  refine ae_of_all _ fun τ h => ?_
  by_contra hτ
  refine h ?_
  rw [gammaPDF, gammaPDFReal_five, indicator_of_notMem (by simpa using hτ), ENNReal.ofReal_zero]

/-- The moments of the Gamma law with parameters `5` and `1`. -/
theorem gamma_five_rpow {a : ℝ} (ha : -5 < a) :
    Integrable (fun τ => τ ^ a) (gammaMeasure 5 1) ∧
      ∫ τ, τ ^ a ∂(gammaMeasure 5 1) = Real.Gamma (a + 5) / 24 := by
  have ha5 : 0 < a + 5 := by linarith
  have e : EqOn (fun τ : ℝ => τ ^ 4 * Real.exp (-τ) / 24 * τ ^ a)
      (fun τ => 24⁻¹ * (Real.exp (-τ) * τ ^ (a + 5 - 1))) (Ioi 0) := by
    intro τ hτ
    have : τ ^ (a + 5 - 1) = τ ^ 4 * τ ^ a := by
      rw [show a + 5 - 1 = a + (4 : ℕ) by push_cast; ring, Real.rpow_add_natCast (ne_of_gt hτ),
        mul_comm]
    simp only [this]
    ring
  constructor
  · rw [integrable_gamma_five_iff]
    exact IntegrableOn.congr_fun ((Real.GammaIntegral_convergent ha5).const_mul 24⁻¹) e.symm
      measurableSet_Ioi
  · rw [integral_gamma_five, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      ← Real.Gamma_eq_integral ha5, inv_mul_eq_div]

theorem measurable_mixMap (r : ℝ) : Measurable fun τ : ℝ => 2 * r * √τ :=
  Real.continuous_sqrt.measurable.const_mul _

theorem integral_mixLaw (r : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ s, F s ∂(mixLaw r) = ∫ τ, F (2 * r * √τ) ∂(gammaMeasure 5 1) :=
  integral_map (measurable_mixMap r).aemeasurable hF.aestronglyMeasurable

theorem integrable_mixLaw_iff (r : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F (mixLaw r) ↔ Integrable (fun τ => F (2 * r * √τ)) (gammaMeasure 5 1) :=
  integrable_map_measure hF.aestronglyMeasurable (measurable_mixMap r).aemeasurable

instance isProbabilityMeasure_gamma_five : IsProbabilityMeasure (gammaMeasure 5 1) :=
  isProbabilityMeasure_gammaMeasure (by norm_num) one_pos

instance isProbabilityMeasure_mixLaw (r : ℝ) : IsProbabilityMeasure (mixLaw r) := by
  unfold mixLaw
  infer_instance

/-- `∫ (s / r) μ_r(ds) ≤ 6`. -/
theorem mixLaw_moment_div {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => s / r) (mixLaw r) ∧ ∫ s, s / r ∂(mixLaw r) ≤ 6 := by
  have hF : Measurable fun s : ℝ => s / r := measurable_id.div_const r
  rw [integrable_mixLaw_iff r hF, integral_mixLaw r hF]
  have h1 := gamma_five_rpow (a := 1) (by norm_num)
  have hG : ∫ τ, τ ^ (1 : ℝ) ∂(gammaMeasure 5 1) = 5 := by
    have h6 : Real.Gamma (1 + 5) = 120 := by
      rw [show (1 : ℝ) + 5 = (5 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [h1.2, h6]
    norm_num
  have hi : Integrable (fun τ : ℝ => 1 + τ ^ (1 : ℝ)) (gammaMeasure 5 1) :=
    (integrable_const 1).add h1.1
  have hle : ∀ᵐ τ ∂(gammaMeasure 5 1), 2 * r * √τ / r ≤ 1 + τ ^ (1 : ℝ) := by
    filter_upwards [ae_pos_gamma_five] with τ hτ
    have hs := Real.sq_sqrt hτ.le
    rw [Real.rpow_one, show 2 * r * √τ / r = 2 * √τ by field_simp]
    nlinarith [sq_nonneg (√τ - 1)]
  have hint : Integrable (fun τ => 2 * r * √τ / r) (gammaMeasure 5 1) := by
    refine hi.mono' ((measurable_mixMap r).div_const r).aestronglyMeasurable ?_
    filter_upwards [hle] with τ h
    rw [Real.norm_of_nonneg (by positivity)]
    exact h
  refine ⟨hint, (integral_mono_ae hint hi hle).trans (le_of_eq ?_)⟩
  rw [integral_add (integrable_const 1) h1.1, hG, integral_const, probReal_univ, one_smul]
  norm_num

end HDHC.Plane.P7
