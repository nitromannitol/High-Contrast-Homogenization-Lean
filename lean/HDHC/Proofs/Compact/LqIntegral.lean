module

public import HDHC.Defs.Walk.Environment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The norm `L^q` of an integral of random fields

Used for the moment hypothesis of C3c, C22. The bound is Minkowski's inequality with the supremum in
place of the integral of the norms.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

namespace TrialLoad

theorem lqNorm_lintegral_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {Q : Measure Ω}
    [SFinite Q] {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ} (hq : 1 < q) {X : α → Ω → ℝ≥0∞}
    (hX : Measurable fun p : α × Ω => X p.1 p.2) {B : ℝ≥0∞}
    (hB : ∀ᵐ a ∂μ, lqNorm q (X a) Q ≤ B) :
    lqNorm q (fun x => ∫⁻ a, X a x ∂μ) Q ≤ μ Set.univ * B := by
  have hq0 : 0 < q := by linarith
  have hpq := Real.HolderConjugate.conjExponent hq
  set p := q.conjExponent with hp
  have hp0 : 0 < p := hpq.symm.pos
  have h1 : ∀ x, (∫⁻ a, X a x ∂μ) ^ q ≤ (∫⁻ a, X a x ^ q ∂μ) * μ Set.univ ^ (q / p) := fun x => by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (hX.comp measurable_prodMk_right : Measurable fun a => X a x).aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
    refine (ENNReal.rpow_le_rpow h hq0.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
    rfl
  have h2 : ∀ᵐ a ∂μ, ∫⁻ x, X a x ^ q ∂Q ≤ B ^ q := by
    filter_upwards [hB] with a ha
    have := ENNReal.rpow_le_rpow ha hq0.le
    rwa [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at this
  have hμ : μ Set.univ ^ (q / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
  have h3 : ∫⁻ x, (∫⁻ a, X a x ∂μ) ^ q ∂Q ≤ (μ Set.univ * B) ^ q := by
    calc _ ≤ ∫⁻ x, (∫⁻ a, X a x ^ q ∂μ) * μ Set.univ ^ (q / p) ∂Q := lintegral_mono h1
      _ = (∫⁻ a, ∫⁻ x, X a x ^ q ∂Q ∂μ) * μ Set.univ ^ (q / p) := by
          rw [lintegral_mul_const' _ _ hμ, lintegral_lintegral_swap]
          exact ((hX.comp measurable_swap).pow_const q).aemeasurable
      _ ≤ (∫⁻ _a, B ^ q ∂μ) * μ Set.univ ^ (q / p) := by
          gcongr ?_ * _
          exact lintegral_mono_ae h2
      _ = _ := by
          rw [lintegral_const, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, mul_comm]
          congr 1
          have e : q = 1 + q / p := by
            have := hpq.inv_add_inv_eq_one
            field_simp at this ⊢
            linarith
          conv_rhs => rw [e, ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),
            ENNReal.rpow_one]
  unfold lqNorm
  refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end TrialLoad

end HDHC
