module

public import HDHC.Defs.Walk.Environment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# A bounded-up-to-losses factor in a mean

For `LowerLevelMeans` and `LowerLevelFields`. Let `X ≥ 0` have the mean at most `e` and a higher
moment `p > 1` that is polynomial, `‖X‖_p ≤ (2KU)^C₁ e`, and let `Z` be one-tame. Then `𝔼 X Z ≲_U
e`. The paper uses the good event of C3b here; the proof below truncates `Z` at `(2K)^c U^δ`
instead.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.CompactK12

theorem lintegral_mul_le_of_tame (prof : ℝ → ℝ → ℝ) {p C₁ δ : ℝ} (hp : 1 < p) (hC₁ : 0 ≤ C₁)
    (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (K U : ℝ) (e : ℝ≥0∞) (X Z : Ω → ℝ≥0∞),
      1 < K → 1 ≤ U → Measurable X → Measurable Z → HasLossProfile prof K U Z 1 μ →
      ∫⁻ x, X x ∂μ ≤ e → (∫⁻ x, X x ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal ((2 * K * U) ^ C₁) * e →
      ∫⁻ x, X x * Z x ∂μ ≤ lossFactor K U C δ * e := by
  set N : ℝ := 2 * C₁ / δ + 1 with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 2 * C₁ / δ := by positivity
    rw [hN]; linarith
  set p' : ℝ := p / (p - 1) with hp'
  have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hp'1 : 1 ≤ p' := by
    rw [hp', one_le_div (by linarith)]
    linarith
  set q : ℝ := (N + 1) * p' with hq
  have hq1 : 1 ≤ q := one_le_mul_of_one_le_of_one_le (by linarith) hp'1
  set a : ℝ := prof q (δ / 2) with ha
  set c : ℝ := C₁ + 2 * |a| with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + 1, by linarith, fun Ω _ μ K U e X Z hK hU hX hZ hprof hXe hXp => ?_⟩
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  set T : ℝ := (2 * K) ^ c * U ^ δ with hT
  have hT0 : 0 < T := mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hU0 _)
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hc0)
    (Real.one_le_rpow hU hδ.le)
  set t : ℝ≥0∞ := ENNReal.ofReal T with ht
  have ht0 : t ≠ 0 := by simpa [ht] using hT0
  have htt : t ≠ ∞ := ENNReal.ofReal_ne_top
  have htN0 : t ^ N ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht0) htt).ne'
  have htNt : t ^ N ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) htt
  -- pointwise truncation
  have hpt : ∀ x, X x * Z x ≤ t * X x + (t ^ N)⁻¹ * (X x * Z x ^ (N + 1)) := by
    intro x
    rcases le_total (Z x) t with h | h
    · refine le_add_right ?_
      rw [mul_comm t]
      exact mul_le_mul_right h _
    · refine le_add_left ?_
      have h1 : t ^ N ≤ Z x ^ N := ENNReal.rpow_le_rpow h (by linarith)
      have h2 : Z x ^ (N + 1) = Z x ^ N * Z x := by
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      calc X x * Z x = (t ^ N)⁻¹ * t ^ N * (X x * Z x) := by
            rw [ENNReal.inv_mul_cancel htN0 htNt, one_mul]
        _ ≤ (t ^ N)⁻¹ * Z x ^ N * (X x * Z x) := by gcongr
        _ = (t ^ N)⁻¹ * (X x * Z x ^ (N + 1)) := by rw [h2]; ring
  -- the large part
  have hZq : (∫⁻ x, (Z x ^ (N + 1)) ^ p' ∂μ) ^ (1 / p') ≤
      (lossFactor K U a (δ / 2)) ^ (N + 1) := by
    have h := hprof q (δ / 2) hq1 (by linarith)
    rw [mul_one, lqNorm] at h
    have e1 : (∫⁻ x, (Z x ^ (N + 1)) ^ p' ∂μ) ^ (1 / p') =
        ((∫⁻ x, Z x ^ q ∂μ) ^ (1 / q)) ^ (N + 1) := by
      rw [← ENNReal.rpow_mul]
      congr 1
      · exact lintegral_congr fun x => by rw [← ENNReal.rpow_mul]
      · rw [hq]
        have : N + 1 ≠ 0 := by linarith
        field_simp
    rw [e1]
    exact ENNReal.rpow_le_rpow h (by linarith)
  have hlarge : ∫⁻ x, X x * Z x ^ (N + 1) ∂μ ≤
      ENNReal.ofReal ((2 * K * U) ^ C₁) * e * (lossFactor K U a (δ / 2)) ^ (N + 1) := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hX.aemeasurable
      (hZ.pow_const _).aemeasurable).trans ?_
    exact mul_le_mul' hXp hZq
  have hsmall : (t ^ N)⁻¹ * (ENNReal.ofReal ((2 * K * U) ^ C₁) *
      (lossFactor K U a (δ / 2)) ^ (N + 1)) ≤ 1 := by
    rw [ENNReal.inv_mul_le_iff htN0 htNt, mul_one]
    have hl : 0 ≤ (2 * K) ^ a * U ^ (δ / 2) :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    rw [lossFactor, ht, ENNReal.ofReal_rpow_of_nonneg hl (by linarith),
      ENNReal.ofReal_rpow_of_nonneg hT0.le (by linarith),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (2 * K * U) ^ C₁ * ((2 * K) ^ a * U ^ (δ / 2)) ^ (N + 1) =
        (2 * K) ^ (C₁ + a * (N + 1)) * U ^ (C₁ + δ / 2 * (N + 1)) := by
      rw [Real.mul_rpow h2K0.le hU0.le, Real.mul_rpow (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg hU0.le _), ← Real.rpow_mul h2K0.le, ← Real.rpow_mul hU0.le,
        Real.rpow_add h2K0, Real.rpow_add hU0]
      ring
    have e2 : T ^ N = (2 * K) ^ (c * N) * U ^ (δ * N) := by
      rw [hT, Real.mul_rpow (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _),
        ← Real.rpow_mul h2K0.le, ← Real.rpow_mul hU0.le]
    have h1 : C₁ + a * (N + 1) ≤ c * N := by
      have h2 : a * (N + 1) ≤ 2 * |a| * N := by
        calc a * (N + 1) ≤ |a| * (N + 1) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |a| * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = 2 * |a| * N := by ring
      have h3 : C₁ ≤ C₁ * N := le_mul_of_one_le_right hC₁ hN1
      rw [hc, add_mul]
      linarith
    have h4 : C₁ + δ / 2 * (N + 1) ≤ δ * N := by
      have h5 : δ * N = 2 * C₁ + δ := by
        rw [hN]
        field_simp
      nlinarith [h5]
    rw [e1, e2]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K h1)
      (Real.rpow_le_rpow_of_exponent_le hU h4) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg h2K0.le _)
  have hfin : t + 1 ≤ lossFactor K U (c + 1) δ := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    rw [ht, h1, ← ENNReal.ofReal_add hT0.le zero_le_one, lossFactor]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (2 * K) ^ (c + 1) * U ^ δ = 2 * K * T := by
      rw [hT, Real.rpow_add h2K0, Real.rpow_one]
      ring
    rw [h2]
    nlinarith
  calc ∫⁻ x, X x * Z x ∂μ
      ≤ ∫⁻ x, (t * X x + (t ^ N)⁻¹ * (X x * Z x ^ (N + 1))) ∂μ := lintegral_mono hpt
    _ = t * ∫⁻ x, X x ∂μ + (t ^ N)⁻¹ * ∫⁻ x, X x * Z x ^ (N + 1) ∂μ := by
        rw [lintegral_add_left (hX.const_mul _), lintegral_const_mul _ hX,
          lintegral_const_mul _ (hX.fun_mul (hZ.pow_const _))]
    _ ≤ t * e + (t ^ N)⁻¹ * (ENNReal.ofReal ((2 * K * U) ^ C₁) * e *
          (lossFactor K U a (δ / 2)) ^ (N + 1)) := by
        gcongr
    _ = t * e + ((t ^ N)⁻¹ * (ENNReal.ofReal ((2 * K * U) ^ C₁) *
          (lossFactor K U a (δ / 2)) ^ (N + 1))) * e := by ring
    _ ≤ t * e + 1 * e := by gcongr
    _ = (t + 1) * e := by ring
    _ ≤ lossFactor K U (c + 1) δ * e := by gcongr

end HDHC.CompactK12
