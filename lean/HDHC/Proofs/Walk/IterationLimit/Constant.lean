module

public import HDHC.Defs.Walk.Environment

/-!
# Absorbing numbers into the factor `(2K)^c`

Helpers for `IterationLimit.Stmt`, `IsotropicOscillation.Stmt` and `IterationChoice.Stmt`.
-/

public section

open scoped ENNReal

namespace HDHC.W9

theorem self_le_two_rpow (x : ℝ) : x ≤ (2 : ℝ) ^ x := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans (by positivity)
  · have h1 := Nat.lt_two_pow_self (n := ⌊x⌋₊)
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ 2 ^ (⌊x⌋₊ : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h1
    exact (Nat.lt_floor_add_one x).le.trans
      (h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le h.le)))

/-- A number `x` is at most `B^x` for `B ≥ 2`. -/
theorem le_rpow_self_of_two_le {B x : ℝ} (hB : 2 ≤ B) (hx : 0 ≤ x) : x ≤ B ^ x :=
  (self_le_two_rpow x).trans (Real.rpow_le_rpow (by norm_num) hB hx)

theorem ofReal_mul_lossFactor_le {K T c δ C : ℝ} (hK : 1 ≤ K) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ENNReal.ofReal C * lossFactor K T c δ ≤ lossFactor K T (c + C) δ := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h0 : (0 : ℝ) < 2 * K := by linarith
  rw [lossFactor, lossFactor, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_right (le_rpow_self_of_two_le h2K hC)
    (mul_nonneg (Real.rpow_nonneg h0.le c) (Real.rpow_nonneg hT δ))
  rw [Real.rpow_add h0]
  linear_combination h

end HDHC.W9
