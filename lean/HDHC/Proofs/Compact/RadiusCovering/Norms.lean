module

public import HDHC.Defs.Walk.Environment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The norms `lqNorm` and the factor `lossFactor`

Helper of `CompactOneRadius.Stmt` and `MomentAmplification.Stmt`: monotonicity, homogeneity and
Minkowski's inequality for `lqNorm`, and the absorption of a constant into `lossFactor`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.CompactK2

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {q : ℝ}

theorem lqNorm_mono_ae (hq : 0 ≤ q) {X Y : Ω → ℝ≥0∞} (h : ∀ᵐ x ∂Q, X x ≤ Y x) :
    lqNorm q X Q ≤ lqNorm q Y Q := by
  unfold lqNorm
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [h] with x hx
  exact ENNReal.rpow_le_rpow hx hq

theorem lqNorm_const_mul (hq : 0 < q) {c : ℝ≥0∞} (hc : c ≠ ⊤) (X : Ω → ℝ≥0∞) :
    lqNorm q (fun x => c * X x) Q = c * lqNorm q X Q := by
  unfold lqNorm
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Minkowski's inequality for a finite sum. -/
theorem lqNorm_sum_le (hq : 1 ≤ q) {ι : Type*} (t : Finset ι) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ t, AEMeasurable (X i) Q) :
    lqNorm q (fun x => ∑ i ∈ t, X i x) Q ≤ ∑ i ∈ t, lqNorm q (X i) Q := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  induction t using Finset.induction_on with
  | empty =>
    simp [lqNorm, ENNReal.zero_rpow_of_pos hq0, hq0]
  | insert a t ha ih =>
    have h1 := hX a (Finset.mem_insert_self a t)
    have h2 : ∀ i ∈ t, AEMeasurable (X i) Q := fun i hi => hX i (Finset.mem_insert_of_mem hi)
    have h3 : AEMeasurable (fun x => ∑ i ∈ t, X i x) Q := Finset.aemeasurable_fun_sum t h2
    simp only [Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl (ih h2))
    exact ENNReal.lintegral_Lp_add_le h1 h3 hq

/-- A constant below `(2K)^a` is absorbed into the exponent of the loss factor. -/
theorem ofReal_mul_lossFactor_le {A K a C T δ : ℝ} (hK : 0 < K) (hT : 0 ≤ T)
    (h : A ≤ (2 * K) ^ a) :
    ENNReal.ofReal A * lossFactor K T C δ ≤ lossFactor K T (C + a) δ := by
  have h2K : 0 < 2 * K := by positivity
  unfold lossFactor
  rw [← ENNReal.ofReal_mul' (mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hT _)),
    Real.rpow_add h2K]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Real.rpow_nonneg h2K.le C) (Real.rpow_nonneg hT δ))
  refine h1.trans (le_of_eq ?_)
  ring

end HDHC.CompactK2
