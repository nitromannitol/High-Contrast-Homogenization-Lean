module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import HDHC.Defs.Walk.Environment

/-!
# The centred projection of a random variable and its moments

Helpers for `InteriorProjection.Stmt`: for `G = E[F | m] - E[F]`, `‖G‖_q ≤ 2 ‖F‖_q`, `E[F G] =
E[G²]` and `Var E[F | m] = E[G²]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H7

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → ℝ}

/-- `E[F | m] - E[F]`. -/
noncomputable def cenProj (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (F : Ω → ℝ) (x : Ω) : ℝ :=
  (μ[F | m]) x - ∫ y, F y ∂μ

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_cenProj : StronglyMeasurable[m] (cenProj m μ F) :=
  stronglyMeasurable_condExp.sub stronglyMeasurable_const

theorem eLpNorm_cenProj_le (hF : AEStronglyMeasurable F μ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {B : ℝ≥0∞} (hB : eLpNorm F q μ ≤ B) : eLpNorm (cenProj m μ F) q μ ≤ 2 * B := by
  have h2 : eLpNorm (fun _ : Ω => ∫ y, F y ∂μ) q μ ≤ B := by
    rw [eLpNorm_const _ (by
        intro h
        rw [h] at hq
        exact absurd hq (by simp)) (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hF]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hq).trans hB
  have h3 : cenProj m μ F = μ[F | m] - fun _ => ∫ y, F y ∂μ := rfl
  rw [h3, two_mul]
  refine (eLpNorm_sub_le hq).trans (add_le_add ?_ h2)
  exact (eLpNorm_condExp_le_eLpNorm F hq).trans hB

theorem integral_cenProj (hm : m ≤ m0) : ∫ x, cenProj m μ F x ∂μ = 0 := by
  unfold cenProj
  rw [integral_sub integrable_condExp (integrable_const _), integral_condExp hm,
    integral_const, probReal_univ, one_smul, sub_self]

theorem integral_mul_cenProj (hm : m ≤ m0) (hF : MemLp F 2 μ)
    (hG : MemLp (cenProj m μ F) 2 μ) :
    ∫ x, F x * cenProj m μ F x ∂μ = ∫ x, cenProj m μ F x ^ 2 ∂μ := by
  have hFi : Integrable F μ := hF.integrable one_le_two
  have hGi : Integrable (cenProj m μ F) μ := hG.integrable one_le_two
  have hGF : Integrable (cenProj m μ F * F) μ := hG.integrable_mul hF
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := m)
    stronglyMeasurable_cenProj hGF hFi
  have h2 : ∫ x, F x * cenProj m μ F x ∂μ =
      ∫ x, cenProj m μ F x * (μ[F | m]) x ∂μ := by
    have h3 := integral_condExp (μ := μ) hm (f := cenProj m μ F * F)
    rw [integral_congr_ae h1] at h3
    simp only [Pi.mul_apply] at h3
    rw [h3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have h4 : ∀ x, cenProj m μ F x * (μ[F | m]) x =
      cenProj m μ F x ^ 2 + (∫ y, F y ∂μ) * cenProj m μ F x := by
    intro x
    unfold cenProj
    ring
  rw [h2, integral_congr_ae (Filter.Eventually.of_forall h4),
    integral_add hG.integrable_sq (hGi.const_mul _), integral_const_mul,
    integral_cenProj hm, mul_zero, add_zero]

theorem evariance_condExp_eq (hm : m ≤ m0) (hG : MemLp (cenProj m μ F) 2 μ) :
    evariance (μ[F | m]) μ = ENNReal.ofReal (∫ x, cenProj m μ F x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hG.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  unfold evariance
  refine lintegral_congr fun x => ?_
  rw [integral_condExp hm, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The even moments from the `L^q` norm. -/
theorem lintegral_pow_le {G : Ω → ℝ} (hG : AEStronglyMeasurable G μ) {q : ℕ} (hq : q ≠ 0)
    (heven : Even q) {N : ℝ} (hN : 0 ≤ N) (h : eLpNorm G q μ ≤ ENNReal.ofReal N) :
    ∫⁻ x, ENNReal.ofReal (G x ^ q) ∂μ ≤ ENNReal.ofReal (N ^ q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hq) (ENNReal.natCast_ne_top _)
    hG, ENNReal.toReal_natCast] at h
  have h1 := ENNReal.rpow_le_rpow h (Nat.cast_nonneg q)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hq), ENNReal.rpow_one,
    ENNReal.rpow_natCast] at h1
  rw [ENNReal.ofReal_pow hN]
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h1
  rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    heven.pow_abs]

/-- The moment bound of a test, with `2K ≤ T`, `e_t ≤ E` and `E B = e₁`. -/
theorem eLpNorm_le_of_test {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F Q) {w T q Cq E B e1 : ℝ} {se : ℝ≥0∞} (hw : 0 ≤ w)
    (hwT : w ≤ T) (hC : 0 ≤ Cq) (hq : 0 < q) (hE : 0 ≤ E) (he1 : 0 ≤ e1) (hEB : E * B = e1)
    (hse : se ≤ ENNReal.ofReal E)
    (h : lqNorm q (fun x => ENNReal.ofReal |F x|) Q ≤
      ENNReal.ofReal ((w * T) ^ Cq) * (se * ENNReal.ofReal B) ^ (1 / 2 : ℝ)) :
    eLpNorm F (ENNReal.ofReal q) Q ≤ ENNReal.ofReal (T ^ (2 * Cq) * √e1) := by
  have hT : 0 ≤ T := hw.trans hwT
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hF,
    ENNReal.toReal_ofReal hq.le]
  have h1 : lqNorm q (fun x => ENNReal.ofReal |F x|) Q = (∫⁻ x, ‖F x‖ₑ ^ q ∂Q) ^ (1 / q) := by
    simp only [lqNorm, Real.enorm_eq_ofReal_abs]
  rw [← h1]
  refine h.trans ?_
  have h2 : (w * T) ^ Cq ≤ T ^ (2 * Cq) := by
    rw [Real.rpow_mul hT, Real.rpow_two, sq]
    exact Real.rpow_le_rpow (mul_nonneg hw hT) (mul_le_mul_of_nonneg_right hwT hT) hC
  have h3 : (se * ENNReal.ofReal B) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√e1) := by
    have h4 : se * ENNReal.ofReal B ≤ ENNReal.ofReal e1 := by
      refine (mul_le_mul' hse le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hE, hEB]
    refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg he1 (by norm_num), ← Real.sqrt_eq_rpow]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h3

end HDHC.H7
