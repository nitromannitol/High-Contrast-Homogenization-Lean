module

public import HDHC.Proofs.ThreeStart.LinearVariance.Samplewise
public import HDHC.Defs.Walk.Environment

/-!
# Variance of a linear observation: the moments of the weighted data

Target `LinearVariance.Stmt`. By stationarity every weight has the moments of the weight of the cell
`C_0`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.LinearVarianceT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

theorem one_le_two_mul {K : ℝ} (hK : 1 ≤ K) : 1 ≤ 2 * K := by linarith

/-- A nonnegative number is at most a power of `2 K` that does not depend on `K`. -/
theorem le_two_mul_rpow_ceil (x : ℝ) {K : ℝ} (hK : 1 ≤ K) : x ≤ (2 * K) ^ (⌈x⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  refine (Nat.le_ceil x).trans ?_
  have h1 : (⌈x⌉₊ : ℝ) ≤ 2 ^ ⌈x⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h1.trans (pow_le_pow_left₀ zero_le_two (by linarith) _)

theorem lintegral_weight_rpow {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ a ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH a) := by
  refine le_trans (le_of_eq ?_) (hE.moment a ha)
  have hsm : Measurable (shiftSample (S := S) z) :=
    Measurable.of_eval fun w => measurable_pi_apply (w + z)
  have hf : Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x 0) ^ a :=
    ((hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal).pow_const a
  conv_rhs => rw [← hE.stationary z]
  rw [lintegral_map hf hsm]
  refine lintegral_congr fun x => ?_
  simp [WalkEnv.weights, shiftSample]

/-- `‖Σ_z β_z C H_z^D‖_q ≤ C (2K)^{c(Dq)/q} Σ β_z`. -/
theorem lqNorm_weightSum {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hK : 1 ≤ K)
    (hE : E.IsEnvironment s K U) (F : Finset (Fin d → ℤ)) (a c : (Fin d → ℤ) → Vec d)
    {C D q : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hq : 1 ≤ q) :
    lqNorm q (fun x => ENNReal.ofReal (weightSum F (E.weights x) C D a c)) E.law ≤
      ENNReal.ofReal (C * (2 * K) ^ (s.cH (D * q) / q) *
        ∑ z ∈ F, (vecNormSq (a z) + vecNormSq (c z))) := by
  set β : (Fin d → ℤ) → ℝ := fun z => vecNormSq (a z) + vecNormSq (c z) with hβ
  have hβ0 : ∀ z, 0 ≤ β z := fun z => add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _)
  set B : ℝ := ∑ z ∈ F, β z with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun z _ => hβ0 z
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
  have hDq : 1 ≤ D * q := one_le_mul_of_one_le_of_one_le hD hq
  have h2K : (0 : ℝ) < 2 * K := by linarith
  set Y : Sample d S → (Fin d → ℤ) → ℝ≥0∞ := fun x z => ENNReal.ofReal (E.weights x z) ^ D with hY
  have hYm : ∀ z, Measurable fun x => Y x z := fun z =>
    ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const D
  have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal (weightSum F (E.weights x) C D a c) ^ q ≤
      ENNReal.ofReal C ^ q * ((ENNReal.ofReal B) ^ (q - 1) *
        ∑ z ∈ F, ENNReal.ofReal (β z) * Y x z ^ q) := by
    filter_upwards [hE.isNetworkField] with x hx
    have h1 : ENNReal.ofReal (weightSum F (E.weights x) C D a c) =
        ENNReal.ofReal C * ∑ z ∈ F, ENNReal.ofReal (β z) * Y x z := by
      have h0 : ∀ z, (0 : ℝ) ≤ E.weights x z := fun z => zero_le_one.trans (hx.one_le_H z)
      rw [weightSum, ENNReal.ofReal_sum_of_nonneg fun z _ =>
        mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (h0 z) _)) (hβ0 z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (h0 z) _)), ENNReal.ofReal_mul hC,
        show Y x z = ENNReal.ofReal (E.weights x z ^ D) from
          ENNReal.ofReal_rpow_of_nonneg (h0 z) (zero_le_one.trans hD)]
      ring
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    refine mul_le_mul_right ?_ _
    have h2 := ENNReal.inner_le_weight_mul_Lp_of_nonneg F hq (fun z => ENNReal.ofReal (β z))
      (Y x)
    have h3 := ENNReal.rpow_le_rpow h2 hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
      show (1 - q⁻¹) * q = q - 1 by rw [sub_mul, one_mul, inv_mul_cancel₀ hq0.ne'],
      ← ENNReal.ofReal_sum_of_nonneg fun z _ => hβ0 z] at h3
    exact h3
  have hmom : ∀ z, ∫⁻ x, Y x z ^ q ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH (D * q)) := by
    intro z
    simp only [hY, ← ENNReal.rpow_mul]
    exact lintegral_weight_rpow hE z hDq
  have hint : ∫⁻ x, ENNReal.ofReal (weightSum F (E.weights x) C D a c) ^ q ∂E.law ≤
      (ENNReal.ofReal C * ENNReal.ofReal B) ^ q *
        ENNReal.ofReal ((2 * K) ^ s.cH (D * q)) := by
    refine (lintegral_mono_ae hpt).trans ?_
    have hm : ∀ z ∈ F, Measurable fun x => ENNReal.ofReal (β z) * Y x z ^ q := fun z _ =>
      ((hYm z).pow_const q).const_mul _
    rw [lintegral_const_mul _ ((Finset.measurable_sum F hm).const_mul _),
      lintegral_const_mul _ (Finset.measurable_sum F hm), lintegral_finsetSum F hm]
    have h1 : ∑ z ∈ F, ∫⁻ x, ENNReal.ofReal (β z) * Y x z ^ q ∂E.law ≤
        ENNReal.ofReal B * ENNReal.ofReal ((2 * K) ^ s.cH (D * q)) := by
      rw [hB, ENNReal.ofReal_sum_of_nonneg fun z _ => hβ0 z, Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [lintegral_const_mul _ ((hYm z).pow_const q)]
      exact mul_le_mul_right (hmom z) _
    refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans_eq ?_
    have h2 : ENNReal.ofReal B ^ (q - 1) * ENNReal.ofReal B = ENNReal.ofReal B ^ q := by
      conv_lhs => arg 2; rw [← ENNReal.rpow_one (ENNReal.ofReal B)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← h2]
    ring
  rw [lqNorm]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne',
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2K _), ← Real.rpow_mul h2K.le,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC hB0), ← div_eq_mul_inv]
  congr 1
  ring

/-- Lower integrals are superadditive; no measurability is needed. -/
theorem sum_lintegral_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    (f : ι → Ω → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Cauchy-Schwarz for the integral over an event. -/
theorem setLIntegral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : Set Ω}
    (hG : MeasurableSet G) {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) :
    ∫⁻ x in G, Z x ∂μ ≤ μ G ^ (1 / 2 : ℝ) * lqNorm 2 Z μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := G.indicator (1 : Ω → ℝ≥0∞)) (g := Z) (measurable_one.indicator hG).aemeasurable
    hZ.aemeasurable
  have h1 : ∫⁻ x, (G.indicator (1 : Ω → ℝ≥0∞) * Z) x ∂μ = ∫⁻ x in G, Z x ∂μ := by
    rw [← lintegral_indicator hG]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ G <;> simp [hx]
  have h2 : ∫⁻ x, (G.indicator (1 : Ω → ℝ≥0∞) x) ^ (2 : ℝ) ∂μ = μ G := by
    rw [← lintegral_indicator_one hG]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ G <;> simp [hx]
  rwa [h1, h2] at h

theorem lintegral_le_lqNorm_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ≥0∞) :
    ∫⁻ x, Z x ∂μ = lqNorm 1 Z μ := by
  simp [lqNorm]

end HDHC.LinearVarianceT1

namespace HDHC.LinearVarianceT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- `lqNorm_weightSum` with the constant written as a power of `2 K`. -/
theorem lqNorm_weightSum_le {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hK : 1 ≤ K)
    (hE : E.IsEnvironment s K U) (F : Finset (Fin d → ℤ)) (a c : (Fin d → ℤ) → Vec d)
    {C D q : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hq : 1 ≤ q) :
    lqNorm q (fun x => ENNReal.ofReal (weightSum F (E.weights x) C D a c)) E.law ≤
      ENNReal.ofReal ((2 * K) ^ ((⌈C⌉₊ : ℝ) + s.cH (D * q) / q) *
        ∑ z ∈ F, (vecNormSq (a z) + vecNormSq (c z))) := by
  refine (lqNorm_weightSum hK hE F a c hC hD hq).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2K : (0 : ℝ) < 2 * K := by linarith
  rw [Real.rpow_add h2K]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_two_mul_rpow_ceil C hK) (Real.rpow_nonneg h2K.le _))
    (Finset.sum_nonneg fun z _ => add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _))

theorem measurable_weightSum {E : WalkEnv d n S} (hw : Measurable E.weight)
    (F : Finset (Fin d → ℤ)) (a c : (Fin d → ℤ) → Vec d) (C D : ℝ) :
    Measurable fun x => ENNReal.ofReal (weightSum F (E.weights x) C D a c) := by
  unfold weightSum
  refine (Finset.measurable_sum F fun z _ => ?_).ennreal_ofReal
  exact (((hw.comp (measurable_pi_apply z)).pow_const D).const_mul C).mul_const _

end HDHC.LinearVarianceT1
