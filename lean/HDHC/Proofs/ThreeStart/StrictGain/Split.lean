module

public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.ThreeStart.StrictGain.Tiles
public import Mathlib.Probability.Moments.Variance

/-!
# Two inequalities for second moments

Steps 3 and 5 of the proof of `StrictGain.Stmt`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.StrictGain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A random variable with mean zero has the smallest second moment about zero. -/
theorem lintegral_sq_le_sq_sub [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (h0 : ∫ x, X x ∂μ = 0) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal ((X x - a) ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal ((X x - a) ^ 2) ∂μ = ∞
  · rw [h]
    exact le_top
  have hm : AEStronglyMeasurable (fun x => X x - a) μ :=
    hX.aestronglyMeasurable.sub aestronglyMeasurable_const
  have h1 : MemLp (fun x => X x - a) 2 μ := by
    refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact lt_top_iff_ne_top.2 h
  have h2 : MemLp X 2 μ := by
    have := h1.add (memLp_const a)
    refine this.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp
  have h3 := h1.integrable_sq
  have h4 := h2.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (Filter.Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : ∫ x, (X x - a) ^ 2 ∂μ = ∫ x, X x ^ 2 ∂μ + a ^ 2 := by
    have h6 : ∀ x, (X x - a) ^ 2 = (X x ^ 2 - 2 * a * X x) + a ^ 2 := fun x => by ring
    simp only [h6]
    rw [integral_add (f := fun x => X x ^ 2 - 2 * a * X x) (h4.sub (hX.const_mul _))
      (integrable_const _), integral_sub h4 (hX.const_mul _), integral_const_mul, h0]
    simp
  rw [h5]
  exact le_add_of_nonneg_right (sq_nonneg a)

/-- If `X = Y + W` has mean zero, then `𝔼 |X|² ≤ 2 Σ_i Var Y_i + 2 𝔼 |W|²`. -/
theorem lintegral_vecNormSq_split [IsProbabilityMeasure μ] {d : ℕ} (X Y W : Ω → Vec d)
    (h : ∀ x, X x = Y x + W x) (hX : ∀ i, Integrable (fun x => X x i) μ)
    (h0 : ∀ i, ∫ x, X x i ∂μ = 0) (hY : ∀ i, AEStronglyMeasurable (fun x => Y x i) μ)
    (hW : ∀ i, AEMeasurable (fun x => W x i) μ) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (X x)) ∂μ ≤
      2 * (∑ i, evariance (fun x => Y x i) μ) +
        2 * ∫⁻ x, ENNReal.ofReal (vecNormSq (W x)) ∂μ := by
  have hsq : ∀ v : Vec d, ENNReal.ofReal (vecNormSq v) = ∑ i, ENNReal.ofReal (v i ^ 2) := by
    intro v
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    simp only [vecNormSq, vecDot, sq]
  have hXm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (X x i ^ 2)) μ := fun i =>
    ((hX i).aemeasurable.pow_const 2).ennreal_ofReal
  have hWm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (W x i ^ 2)) μ := fun i =>
    ((hW i).pow_const 2).ennreal_ofReal
  have hi : ∀ i, ∫⁻ x, ENNReal.ofReal (X x i ^ 2) ∂μ ≤
      2 * evariance (fun x => Y x i) μ + 2 * ∫⁻ x, ENNReal.ofReal (W x i ^ 2) ∂μ := by
    intro i
    set a := ∫ x, Y x i ∂μ with ha
    refine (lintegral_sq_le_sq_sub (hX i) (h0 i) a).trans ?_
    have h1 : ∀ x, ENNReal.ofReal ((X x i - a) ^ 2) ≤
        2 * ENNReal.ofReal ((Y x i - a) ^ 2) + 2 * ENNReal.ofReal (W x i ^ 2) := by
      intro x
      have h2 : (X x i - a) ^ 2 ≤ 2 * (Y x i - a) ^ 2 + 2 * W x i ^ 2 := by
        rw [h x, Pi.add_apply]
        nlinarith [sq_nonneg (Y x i - a - W x i)]
      refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (sq_nonneg _))
        (mul_nonneg zero_le_two (sq_nonneg _)), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have h3 : AEMeasurable (fun x => ENNReal.ofReal ((Y x i - a) ^ 2)) μ :=
      (((hY i).aemeasurable.sub_const a).pow_const 2).ennreal_ofReal
    refine (lintegral_mono h1).trans_eq ?_
    rw [lintegral_add_left' (h3.const_mul _), lintegral_const_mul' _ _ (by finiteness),
      lintegral_const_mul' _ _ (by finiteness)]
    have h4 : evariance (fun x => Y x i) μ = ∫⁻ x, ENNReal.ofReal ((Y x i - a) ^ 2) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [← ha, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [h4]
  simp only [hsq]
  rw [lintegral_finsetSum' _ fun i _ => hXm i, lintegral_finsetSum' _ fun i _ => hWm i,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hi i

/-- The second moment of a weighted sum of random vectors with the same bound. -/
theorem lintegral_sum_smul_le {ι : Type*} {d : ℕ} (Z : Finset ι) (α : ι → ℝ)
    (F : ι → Ω → Vec d) (hF : ∀ z, Measurable fun x => ENNReal.ofReal (vecNormSq (F z x)))
    {Φ : ℝ≥0∞} (hΦ : ∀ z ∈ Z, ∫⁻ x, ENNReal.ofReal (vecNormSq (F z x)) ∂μ ≤ Φ) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (∑ z ∈ Z, α z • F z x)) ∂μ ≤
      ENNReal.ofReal ((∑ z ∈ Z, |α z|) ^ 2) * Φ := by
  have h0 : 0 ≤ ∑ z ∈ Z, |α z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ x, ENNReal.ofReal (vecNormSq (∑ z ∈ Z, α z • F z x)) ≤
      ENNReal.ofReal (∑ z ∈ Z, |α z|) *
        ∑ z ∈ Z, ENNReal.ofReal |α z| * ENNReal.ofReal (vecNormSq (F z x)) := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (vecNormSq_sum_smul_le Z α fun z => F z x)).trans_eq ?_
    rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (abs_nonneg _) (vecNormSq_nonneg _)]
    simp only [ENNReal.ofReal_mul (abs_nonneg _)]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun z _ => (hF z).const_mul _, sq, ENNReal.ofReal_mul h0, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => abs_nonneg _, Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hΦ z hz) _

end HDHC.StrictGain
