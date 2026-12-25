import HDHCPlane.Defs.Data
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moments of the random scales

(D3), in the form of the integrals used.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane.P12

variable {α : Type*} [MeasurableSpace α] {P : Measure α}

/-- `𝔼 Z^n ≤ A^n` from `‖Z‖_{L^n} ≤ A`. -/
theorem lintegral_pow_le {Z : α → ℝ} (hZm : Measurable Z) (hZ : ∀ a, 0 ≤ Z a) {n : ℕ}
    (hn : n ≠ 0) {A : ℝ} (h : eLpNorm Z n P ≤ ENNReal.ofReal A) :
    ∫⁻ a, ENNReal.ofReal (Z a) ^ n ∂P ≤ ENNReal.ofReal (max A 0) ^ n := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 (ENNReal.natCast_ne_top n)
    hZm.aestronglyMeasurable, ENNReal.toReal_natCast] at h
  have h1 := ENNReal.rpow_le_rpow h (Nat.cast_nonneg n)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hn), ENNReal.rpow_one,
    ENNReal.rpow_natCast] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
    (le_max_left _ _)) n))
  refine lintegral_congr fun a => ?_
  rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal (hZ a)]

/-- The Cauchy-Schwarz inequality for integrals with values in `[0, ∞]`. -/
theorem lintegral_mul_le_sqrt {f g : α → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    ∫⁻ a, f a * g a ∂P ≤
      (∫⁻ a, f a ^ 2 ∂P) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using this

theorem rpow_half_pow_two_mul (x : ℝ≥0∞) (n : ℕ) : (x ^ (2 * n)) ^ (1 / 2 : ℝ) = x ^ n := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
  congr 1
  push_cast
  ring

end HDHC.Plane.P12
