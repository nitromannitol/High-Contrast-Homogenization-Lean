module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The powers of `2K` and `T` in the two terms of the exit estimate

Helpers of `HDHC.EllipsoidExit.Stmt`.
-/

public section

open scoped ENNReal

namespace HDHC.H4

/-- The good event: `J` boxes give the power `T^{-3 δ J / 16}`, which beats the number of cells. -/
theorem first_term_le {b T C δ w₀ a p : ℝ} {J : ℕ} (hb : 0 < b) (hT : 1 ≤ T)
    (hJ : w₀ + p + 1 ≤ 3 * δ * J / 16) :
    √(T * (b ^ C * T ^ (-(3 * δ / 8))) ^ J) * (b ^ a * T ^ p) ≤
      b ^ (C * J / 2 + a) * T ^ (-w₀) := by
  have hT0 : 0 < T := by linarith
  have e1 : √(T * (b ^ C * T ^ (-(3 * δ / 8))) ^ J) =
      b ^ (C * J / 2) * T ^ (1 / 2 - 3 * δ * J / 16) := by
    have e2 : T * (b ^ C * T ^ (-(3 * δ / 8))) ^ J =
        (b ^ (C * J / 2) * T ^ (1 / 2 - 3 * δ * J / 16)) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hT0.le,
        ← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hT0.le, mul_left_comm]
      congr 1
      · congr 1
        push_cast
        ring
      · nth_rw 1 [← Real.rpow_one T]
        rw [← Real.rpow_add hT0]
        congr 1
        push_cast
        ring
    rw [e2, Real.sqrt_sq (by positivity)]
  have h1 : T ^ (1 / 2 - 3 * δ * J / 16) * T ^ p ≤ T ^ (-w₀) := by
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hJ])
  rw [e1, Real.rpow_add hb]
  calc _ = b ^ (C * J / 2) * b ^ a * (T ^ (1 / 2 - 3 * δ * J / 16) * T ^ p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The exceptional event: with `t ≥ U²` the probability `t^{-M w₀}` is `T^{-2 w₀}`, and the
Cauchy-Schwarz inequality halves the exponents. -/
theorem second_term_le {b U t M w₀ a C : ℝ} (hb : 0 < b) (hU : 0 < U) (hM : 0 ≤ M)
    (hw : 0 ≤ w₀) (ht : U ^ (2 : ℝ) ≤ t) :
    ENNReal.ofReal (b ^ a) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (b ^ C * t ^ (-(M * w₀))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (b ^ (a / 2 + C / 2 + M * w₀) * ((b * U) ^ M) ^ (-w₀)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hU 2) ht
  have hbU : 0 < b * U := mul_pos hb hU
  have h3 : t ^ (-(M * w₀)) ≤ U ^ (-(2 * (M * w₀))) := by
    have h4 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hU 2) ht
      (neg_nonpos.2 (mul_nonneg hM hw))
    rwa [← Real.rpow_mul hU.le, mul_neg] at h4
  have h5 : b ^ C * t ^ (-(M * w₀)) ≤
      (b ^ (C / 2 + M * w₀) * ((b * U) ^ M) ^ (-w₀)) ^ (2 : ℝ) := by
    have e : (b ^ (C / 2 + M * w₀) * ((b * U) ^ M) ^ (-w₀)) ^ (2 : ℝ) =
        b ^ C * U ^ (-(2 * (M * w₀))) := by
      rw [← Real.rpow_mul hbU.le, Real.mul_rpow (Real.rpow_nonneg hb.le _)
        (Real.rpow_nonneg hbU.le _), ← Real.rpow_mul hb.le, ← Real.rpow_mul hbU.le,
        Real.mul_rpow hb.le hU.le, ← mul_assoc, ← Real.rpow_add hb]
      congr 2 <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hb.le _)
  have h6 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hb.le _)
    (Real.rpow_nonneg ht0.le _)) h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg
    (Real.rpow_nonneg hbU.le _) _)), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h6
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb.le _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hb.le _)
      (Real.rpow_nonneg ht0.le _)) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hb.le _) _),
    ← Real.rpow_mul hb.le, add_assoc (a / 2), Real.rpow_add hb, mul_assoc,
    show a * (1 / 2) = a / 2 by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hb.le _))

end HDHC.H4
