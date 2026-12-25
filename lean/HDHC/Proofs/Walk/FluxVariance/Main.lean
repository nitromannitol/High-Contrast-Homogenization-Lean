module

public import HDHC.Proofs.Walk.MassVariance.Pairing
public import HDHC.Proofs.Walk.FluxVariance.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The pairing of the marks with a conditional expectation, and two inequalities

Helpers for node (6.6). -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

/-- Cauchy-Schwarz for the sum of the pairings over a finite set of starts. -/
theorem enorm_sum_pairing_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Y : Finset ι)
    (h m Z C : ι → Ω → ℝ) (f : ι → ℝ) (hm : ∀ i, Measurable (m i)) (hZ : ∀ i, Measurable (Z i))
    (hC : ∀ i, Measurable (C i)) (hm0 : ∀ i, ∀ᵐ q ∂μ, 0 ≤ m i q)
    (heq : ∀ i, ∀ᵐ q ∂μ, h i q = m i q * Z i q) :
    ‖∑ i ∈ Y, ∫ q, h i q * f i * C i q ∂μ‖ₑ ≤
      (∑ i ∈ Y, ENNReal.ofReal (f i ^ 2) *
          ∫⁻ q, ENNReal.ofReal (m i q * Z i q ^ 2) ∂μ) ^ (1 / 2 : ℝ) *
        (∑ i ∈ Y, ∫⁻ q, ENNReal.ofReal (m i q * C i q ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  refine (enorm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (sum_enorm_mul_le Y f (fun i => ∫⁻ q, ENNReal.ofReal (m i q * Z i q ^ 2) ∂μ)
      fun i => ∫⁻ q, ENNReal.ofReal (m i q * C i q ^ 2) ∂μ))
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  set u : Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (√(m i q) * |Z i q|) with hu
  set v : Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (√(m i q) * |C i q|) with hv
  have hum : Measurable u := ((hm i).sqrt.mul (hZ i).norm).ennreal_ofReal
  have hvm : Measurable v := ((hm i).sqrt.mul (hC i).norm).ennreal_ofReal
  have h1 : ∀ᵐ q ∂μ, ‖h i q * f i * C i q‖ₑ = ‖f i‖ₑ * (u q * v q) := by
    filter_upwards [heq i, hm0 i] with q hq h0
    rw [hq, hu, hv]
    simp only []
    rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_mul,
      abs_mul, abs_of_nonneg h0]
    congr 1
    have h4 := Real.mul_self_sqrt h0
    linear_combination (-|Z i q| * |f i| * |C i q|) * h4
  rw [lintegral_congr_ae h1, lintegral_const_mul' _ _ enorm_ne_top]
  refine mul_le_mul' le_rfl ?_
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hum.aemeasurable
    hvm.aemeasurable).trans (le_of_eq ?_)
  have h5 : ∀ w : Ω → ℝ, ∫⁻ q, ENNReal.ofReal (√(m i q) * |w q|) ^ (2 : ℝ) ∂μ =
      ∫⁻ q, ENNReal.ofReal (m i q * w q ^ 2) ∂μ := fun w => by
    refine lintegral_congr_ae ?_
    filter_upwards [hm0 i] with q h0
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt h0, sq_abs]
  rw [hu, hv, h5, h5]

/-- The inequality that absorbs the variance on the right side. -/
theorem le_of_le_add_of_sq_le {V a s τ : ℝ} (hV : 0 ≤ V) (hτ : 0 ≤ τ) (h : V ≤ a + s)
    (hs : s ^ 2 ≤ τ * V) : V ≤ 2 * a + τ := by
  have h1 : s ≤ (τ + V) / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (τ - V)]
  linarith

/-- A series that is absolutely summable off a finite set differs from the sum over that set by at
most the series of the norms off it. -/
theorem enorm_sub_le_tsum_compl {α : Type*} {D : Set α} (hD : D.Finite) (g : α → ℝ) {r F : ℝ}
    (hr : r ≠ 0) (hF : r * ∑' y : (Set.univ : Set α), g y = F)
    (hfin : ∑' y : (Dᶜ : Set α), ‖r * g y‖ₑ < ∞) :
    ‖F - r * ∑' y : D, g y‖ₑ ≤ ∑' y : (Dᶜ : Set α), ‖r * g y‖ₑ := by
  have hsc : Summable fun y : (Dᶜ : Set α) => r * g y := by
    refine Summable.of_norm ?_
    have h := ENNReal.summable_toReal hfin.ne
    simpa only [toReal_enorm] using h
  have hsc' : Summable fun y : (Dᶜ : Set α) => g y :=
    (hsc.mul_left r⁻¹).congr fun y => by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  have hsD : Summable fun y : D => g y := by
    have := hD.to_subtype
    exact Summable.of_finite
  have h1 := hsD.tsum_add_tsum_compl (f := g) hsc'
  have h2 : F - r * ∑' y : D, g y = ∑' y : (Dᶜ : Set α), r * g y := by
    rw [← hF, tsum_univ g, ← h1, tsum_mul_left]
    ring
  rw [h2]
  exact enorm_tsum_le_tsum_enorm

/-- The variance is at most twice the pairing with a part `FD` of `F`, plus the second moment of the
remainder. -/
theorem evariance_le_of_pairing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F FD G : Ω → ℝ} (hF : MemLp F 2 μ) (hFm : Measurable F)
    (hFD : Measurable FD) (hG : G = fun x => F x - ∫ x', F x' ∂μ) {Tl : Ω → ℝ≥0∞}
    (hTl : Measurable Tl) (hdiff : ∀ᵐ x ∂μ, ‖F x - FD x‖ₑ ≤ Tl x) {τ a : ℝ} (hτ : 0 ≤ τ)
    (hTl2 : ∫⁻ x, Tl x ^ 2 ∂μ ≤ ENNReal.ofReal τ) (hmain : |∫ x, FD x * G x ∂μ| ≤ a) :
    ProbabilityTheory.evariance F μ ≤ ENNReal.ofReal (2 * a + τ) := by
  have hGm : Measurable G := hG ▸ hFm.sub_const _
  have hG2 : MemLp G 2 μ := hG ▸ hF.sub (memLp_const _)
  set V : ℝ := ∫ x, G x ^ 2 ∂μ with hVd
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hVl : ENNReal.ofReal V = ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ := by
    rw [hVd, ofReal_integral_eq_lintegral_ofReal hG2.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hGsq : ∫⁻ x, ‖G x‖ₑ ^ 2 ∂μ = ENNReal.ofReal V := by
    rw [hVl]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  set rest : Ω → ℝ := fun x => (F x - FD x) * G x with hrest
  have hrestm : Measurable rest := (hFm.sub hFD).mul hGm
  have hrestle : ∫⁻ x, ‖rest x‖ₑ ∂μ ≤ ∫⁻ x, Tl x * ‖G x‖ₑ ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hdiff] with x hx
    rw [hrest, enorm_mul]
    exact mul_le_mul' hx le_rfl
  have hrestsq : (∫⁻ x, ‖rest x‖ₑ ∂μ) ^ 2 ≤ ENNReal.ofReal (τ * V) := by
    refine (pow_le_pow_left' hrestle 2).trans ?_
    refine (lintegral_mul_sq_le hTl.aemeasurable hGm.enorm.aemeasurable).trans ?_
    rw [ENNReal.ofReal_mul hτ, hGsq]
    exact mul_le_mul' hTl2 le_rfl
  have hrestfin : ∫⁻ x, ‖rest x‖ₑ ∂μ ≠ ∞ := fun h => by
    rw [h, ENNReal.top_pow (by norm_num)] at hrestsq
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hrestsq)
  have hresti : Integrable rest μ := ⟨hrestm.aestronglyMeasurable, hrestfin.lt_top⟩
  have hFGi : Integrable (fun x => F x * G x) μ := hF.integrable_mul hG2
  have hFDGi : Integrable (fun x => FD x * G x) μ := by
    refine (hFGi.sub hresti).congr (Filter.Eventually.of_forall fun x => ?_)
    change F x * G x - (F x - FD x) * G x = FD x * G x
    ring
  have hVsplit : V = (∫ x, FD x * G x ∂μ) + ∫ x, rest x ∂μ := by
    have hGi : Integrable G μ := hG2.integrable one_le_two
    have hG0 : ∫ x, G x ∂μ = 0 := by
      rw [hG, integral_sub (hF.integrable one_le_two) (integrable_const _), integral_const]
      simp
    have h1 : V = ∫ x, F x * G x ∂μ := by
      have h3 : ∀ x, G x ^ 2 = F x * G x - (∫ x', F x' ∂μ) * G x := fun x => by
        rw [hG]
        ring
      rw [hVd]
      simp only [h3]
      rw [integral_sub hFGi (hGi.const_mul _), integral_const_mul, hG0, mul_zero, sub_zero]
    rw [h1, ← integral_add hFDGi hresti]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change F x * G x = FD x * G x + (F x - FD x) * G x
    ring
  have hs2 : |∫ x, rest x ∂μ| ^ 2 ≤ τ * V := by
    have h1 : ‖∫ x, rest x ∂μ‖ₑ ^ 2 ≤ ENNReal.ofReal (τ * V) :=
      (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans hrestsq
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hτ hV0)).1 h1
  have hVle : V ≤ 2 * a + τ := by
    refine le_of_le_add_of_sq_le hV0 hτ ?_ hs2
    calc V = (∫ x, FD x * G x ∂μ) + ∫ x, rest x ∂μ := hVsplit
      _ ≤ a + |∫ x, rest x ∂μ| :=
        add_le_add ((le_abs_self _).trans hmain) (le_abs_self _)
  have hev : ProbabilityTheory.evariance F μ = ENNReal.ofReal V := by
    rw [ProbabilityTheory.evariance_eq_lintegral_ofReal, hVl, hG]
  rw [hev]
  exact ENNReal.ofReal_le_ofReal hVle

/-- The arithmetic of the main term. -/
theorem main_term_identity {t P τ W Lp B U e : ℝ} (ht : 0 < t) (hP : 0 ≤ P) (hτ : 0 ≤ τ)
    (hW : 0 ≤ W) (hLp : 0 ≤ Lp) (hB : 0 ≤ B) (hU : 0 ≤ U) (he : 0 ≤ e) :
    t⁻¹ * (√((P ^ 2 * (√t * τ) * Lp) ^ 2 * (2 * t * (P ^ 2 * τ * B))) *
        √(W ^ 2 * τ * (U * B * t ^ 2) * e)) =
      √2 * (P ^ 3 * W) * τ ^ 2 * (t * B * Lp * √(U * e)) := by
  have h1 : √((P ^ 2 * (√t * τ) * Lp) ^ 2 * (2 * t * (P ^ 2 * τ * B))) *
      √(W ^ 2 * τ * (U * B * t ^ 2) * e) =
      (P ^ 2 * (√t * τ) * Lp) * (√2 * √t * P * τ * W * B * t * √(U * e)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h2 : (P ^ 2 * (√t * τ) * Lp) ^ 2 * (2 * t * (P ^ 2 * τ * B)) *
        (W ^ 2 * τ * (U * B * t ^ 2) * e) =
        ((P ^ 2 * (√t * τ) * Lp) * (√2 * √t * P * τ * W * B * t * √(U * e))) ^ 2 := by
      have e1 := Real.sq_sqrt ht.le
      have e2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have e3 := Real.sq_sqrt (mul_nonneg hU he)
      simp only [mul_pow, e1, e2, e3]
      ring
    rw [h2, Real.sqrt_sq (by positivity)]
  rw [h1]
  have h3 : √t * √t = t := Real.mul_self_sqrt ht.le
  have h4 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  linear_combination (t⁻¹ * P ^ 3 * τ ^ 2 * W * Lp * B * t * √2 * √(U * e)) * h3 +
    (P ^ 3 * τ ^ 2 * W * Lp * B * t * √2 * √(U * e)) * h4

end HDHC.W8
