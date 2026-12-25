import HDHCPlane.Proofs.Kernel.Minkowski
import HDHCPlane.Proofs.Iteration.Oscillation.Smoothing

/-!
# `L^p(Ω)` bounds for spatial averages

Helpers for Lemma `l:osc`: Minkowski's inequality in the form used for means over a set, and the
triangle inequality for `‖·‖_E`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.Plane.P8

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {ν : Measure Z}

/-- The `L^r` norm of a function with values in `[0, ∞]`. -/
noncomputable def lpn (μ : Measure Ω) (r : ℝ) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ a, f a ^ r ∂μ) ^ (1 / r)

theorem lpn_mono_ae {r : ℝ} (hr : 0 ≤ r) {f g : Ω → ℝ≥0∞} (h : ∀ᵐ a ∂μ, f a ≤ g a) :
    lpn μ r f ≤ lpn μ r g := by
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [h] with a ha
  exact ENNReal.rpow_le_rpow ha hr

theorem lpn_add_le {r : ℝ} (hr : 1 ≤ r) {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) : lpn μ r (fun a => f a + g a) ≤ lpn μ r f + lpn μ r g :=
  ENNReal.lintegral_Lp_add_le hf hg hr

theorem lpn_const_mul {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    lpn μ r (fun a => c * f a) = c * lpn μ r f := by
  unfold lpn
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_const_mul _ (hf.pow_const r),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

theorem eLpNorm_le_lpn {G : Ω → ℝ} (hG : AEStronglyMeasurable G μ) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ∞) {f : Ω → ℝ≥0∞} (h : ∀ᵐ a ∂μ, ‖G a‖ₑ ≤ f a) :
    eLpNorm G p μ ≤ lpn μ p.toReal f := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' hG]
  exact lpn_mono_ae ENNReal.toReal_nonneg h

/-- Minkowski: the norm of an integral is at most the integral of the norms. -/
theorem lpn_lintegral_le [SFinite μ] [SFinite ν] {r : ℝ} (hr : 1 ≤ r) {f : Ω → Z → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) {B : Z → ℝ≥0∞}
    (hB : ∀ᵐ z ∂ν, lpn μ r (fun a => f a z) ≤ B z) :
    lpn μ r (fun a => ∫⁻ z, f a z ∂ν) ≤ ∫⁻ z, B z ∂ν :=
  (lintegral_Lp_lintegral_le hf.aemeasurable hr).trans (lintegral_mono_ae hB)

/-- A quadratic mean over `ν`, `ν(Z) ≤ 1`, has norm at most the largest norm, for `r ≥ 2`. -/
theorem lpn_le_of_sq_le [SFinite μ] [SFinite ν] {r : ℝ} (hr : 2 ≤ r) (hν : ν univ ≤ 1)
    {H : Ω → ℝ≥0∞} {F : Ω → Z → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hle : ∀ᵐ a ∂μ, H a ^ 2 ≤ ∫⁻ z, F a z ^ 2 ∂ν) {B : ℝ≥0∞}
    (hB : ∀ᵐ z ∂ν, lpn μ r (fun a => F a z) ≤ B) : lpn μ r H ≤ B := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h2 : (1 : ℝ) ≤ r / 2 := by linarith
  have e : ∀ x : ℝ≥0∞, (x ^ 2) ^ (r / 2) = x ^ r := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hlpn : ∀ f : Ω → ℝ≥0∞, lpn μ (r / 2) (fun a => f a ^ 2) = lpn μ r f ^ 2 := by
    intro f
    unfold lpn
    simp only [e]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    field_simp
  have h1 : lpn μ r H ^ 2 ≤ B ^ 2 := by
    rw [← hlpn]
    refine (lpn_mono_ae (by linarith) hle).trans ?_
    refine (lpn_lintegral_le (B := fun _ => B ^ 2) h2 ?_ ?_).trans ?_
    · exact hF.pow_const 2
    · filter_upwards [hB] with z hz
      rw [hlpn]
      exact pow_le_pow_left₀ zero_le hz 2
    · rw [lintegral_const]
      exact mul_le_of_le_one_right zero_le hν
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1

/-- `‖f + g‖_E ≤ ‖f‖_E + ‖g‖_E`. -/
theorem l2Norm_add_le' {E : Set (Vec 2)} {f g : Vec 2 → ℝ} (hf : MemLp f 2 (volume.restrict E))
    (hg : MemLp g 2 (volume.restrict E)) :
    l2Norm E (fun x => f x + g x) ≤ l2Norm E f + l2Norm E g := by
  have key : ∀ u : Vec 2 → ℝ, MemLp u 2 (volume.restrict E) →
      √(∫ x in E, u x ^ 2) = (eLpNorm u 2 (volume.restrict E)).toReal := by
    intro u hu
    have h0 : 0 ≤ ∫ x in E, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    simp [sq_abs]
  have h0 : 0 ≤ (volume.real E)⁻¹ := inv_nonneg.2 measureReal_nonneg
  have e : ∀ u : Vec 2 → ℝ, l2Norm E u = √((volume.real E)⁻¹) * √(∫ x in E, u x ^ 2) := by
    intro u
    rw [← Real.sqrt_mul h0]
    rfl
  have hfg : MemLp (fun x => f x + g x) 2 (volume.restrict E) := hf.add hg
  rw [e, e f, e g, ← mul_add, key _ hfg, key f hf, key g hg]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

/-- `‖f‖_E² ≤ ∫ F² dν_E` for `ν_E` the normalized measure on `E`, when `|f| ≤ F`. -/
theorem ofReal_l2Norm_sq_le {E : Set (Vec 2)} (hE : MeasurableSet E) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict E)) (h0 : volume E ≠ 0) (h1 : volume E ≠ ⊤)
    {F : Vec 2 → ℝ≥0∞} (hF : ∀ x ∈ E, ‖f x‖ₑ ≤ F x) :
    ENNReal.ofReal (l2Norm E f) ^ 2 ≤ ∫⁻ x, F x ^ 2 ∂((volume E)⁻¹ • volume.restrict E) := by
  have hv : 0 ≤ volumeAverage E fun x => f x ^ 2 :=
    mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  rw [l2Norm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hv,
    lintegral_smul_measure, smul_eq_mul]
  change ENNReal.ofReal ((volume.real E)⁻¹ * ∫ x in E, f x ^ 2) ≤ _
  have hr : 0 < volume.real E := ENNReal.toReal_pos h0 h1
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ENNReal.ofReal_inv_of_pos hr, measureReal_def,
    ENNReal.ofReal_toReal h1,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_restrict_mem hE] with x hx
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ zero_le (hF x hx) 2

end HDHC.Plane.P8
