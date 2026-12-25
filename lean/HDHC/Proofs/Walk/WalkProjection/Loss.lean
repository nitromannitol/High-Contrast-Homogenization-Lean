module

public import HDHC.Proofs.Walk.WalkProjection.Moments

/-!
# Arithmetic of loss factors

The bounds `≲_T` are products with factors `(2K)^c T^e`. These are multiplied and compared here. -/

@[expose] public section

open scoped ENNReal

namespace HDHC.W8

variable {K T : ℝ}

theorem lossFactor_mul (hK : 1 ≤ K) (hT : 1 ≤ T) (c e c' e' : ℝ) :
    lossFactor K T c e * lossFactor K T c' e' = lossFactor K T (c + c') (e + e') := by
  have h1 : (0 : ℝ) < 2 * K := by linarith
  have h2 : (0 : ℝ) < T := by linarith
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)),
    Real.rpow_add h1, Real.rpow_add h2]
  congr 1
  ring

theorem lossFactor_mono (hK : 1 ≤ K) (hT : 1 ≤ T) {c e c' e' : ℝ} (hc : c ≤ c') (he : e ≤ e') :
    lossFactor K T c e ≤ lossFactor K T c' e' := by
  have h1 : (1 : ℝ) ≤ 2 * K := by linarith
  unfold lossFactor
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 hc)
    (Real.rpow_le_rpow_of_exponent_le hT he) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _))

theorem natCast_le_lossFactor (hK : 1 ≤ K) (N : ℕ) : (N : ℝ≥0∞) ≤ lossFactor K T N 0 := by
  unfold lossFactor
  rw [Real.rpow_zero, mul_one, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (natCast_le_two_mul_pow hK N)

theorem ofReal_le_lossFactor (hK : 1 ≤ K) (C : ℝ) : ENNReal.ofReal C ≤ lossFactor K T ⌈C⌉₊ 0 := by
  refine le_trans ?_ (natCast_le_lossFactor hK _)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.le_ceil C)

theorem ofReal_rpow_eq_lossFactor (e : ℝ) (hT : 1 ≤ T) :
    ENNReal.ofReal (T ^ e) = lossFactor K T 0 e := by
  have _ := hT
  simp [lossFactor]

theorem ofReal_self_eq_lossFactor (hT : 1 ≤ T) : ENNReal.ofReal T = lossFactor K T 0 1 := by
  have _ := hT
  simp [lossFactor]

/-- A sum of nonnegative reals with a bound for the number of terms, as a loss. -/
theorem lossFactor_add_one_le (hK : 1 ≤ K) (hT : 1 ≤ T) (c e : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) :
    lossFactor K T c e + 1 ≤ lossFactor K T (c + 1) e := by
  have h1 : (0 : ℝ) < 2 * K := by linarith
  have h2 : 1 ≤ (2 * K) ^ c * T ^ e := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) hc) (Real.one_le_rpow hT he)
  unfold lossFactor
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_add h1, Real.rpow_one]
  have h3 : 0 ≤ (2 * K) ^ c * T ^ e := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 2 * K by linarith) h3]

end HDHC.W8
