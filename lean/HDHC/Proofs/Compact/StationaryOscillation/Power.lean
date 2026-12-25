module

public import HDHC.Proofs.Compact.RadiusCovering.Geometry

/-!
# Powers of `2K` and `t`

Helper for `StationaryOscillation.Stmt` (node C16a): every constant of the proof is kept in the
form `(2K)^a t^b`.
-/

@[expose] public section

open scoped ENNReal

namespace HDHC.CompactK10

/-- `(2K)^a t^b`. -/
noncomputable def pw (K t a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ a * t ^ b)

variable {K t : ℝ}

theorem pw_mul (hK : 1 ≤ K) (ht : 1 ≤ t) (a b a' b' : ℝ) :
    pw K t a b * pw K t a' b' = pw K t (a + a') (b + b') := by
  have h1 : 0 < 2 * K := by linarith
  have h2 : 0 < t := by linarith
  unfold pw
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)),
    Real.rpow_add h1, Real.rpow_add h2]
  congr 1
  ring

theorem pw_mono (hK : 1 ≤ K) (ht : 1 ≤ t) {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    pw K t a b ≤ pw K t a' b' := by
  have h1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2 : (0 : ℝ) < t := by linarith
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 ha)
    (Real.rpow_le_rpow_of_exponent_le ht hb) (Real.rpow_nonneg h2.le _)
    (Real.rpow_nonneg (zero_le_one.trans h1) _))

theorem one_le_pw (hK : 1 ≤ K) (ht : 1 ≤ t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 ≤ pw K t a b := by
  have h := pw_mono hK ht ha hb
  unfold pw at h ⊢
  simpa using h

theorem pw_ne_top (a b : ℝ) : pw K t a b ≠ ∞ := ENNReal.ofReal_ne_top

theorem pw_ne_zero (hK : 1 ≤ K) (ht : 1 ≤ t) (a b : ℝ) : pw K t a b ≠ 0 := by
  have h1 : 0 < 2 * K := by linarith
  have h2 : 0 < t := by linarith
  exact (ENNReal.ofReal_pos.2
    (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _))).ne'

theorem ofReal_le_pw (hK : 1 ≤ K) {c : ℝ} (hc : 0 ≤ c) : ENNReal.ofReal c ≤ pw K t c 0 := by
  unfold pw
  rw [Real.rpow_zero, mul_one]
  exact ENNReal.ofReal_le_ofReal (CompactK2.le_two_mul_rpow hK hc)

theorem pw_time : ENNReal.ofReal t = pw K t 0 1 := by
  unfold pw
  rw [Real.rpow_zero, Real.rpow_one, one_mul]

theorem pw_rpow (hK : 1 ≤ K) (ht : 1 ≤ t) (a b : ℝ) {e : ℝ} (he : 0 ≤ e) :
    pw K t a b ^ e = pw K t (a * e) (b * e) := by
  have h1 : 0 ≤ 2 * K := by linarith
  have h2 : 0 ≤ t := by linarith
  unfold pw
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _))
    he, Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _), ← Real.rpow_mul h1,
    ← Real.rpow_mul h2]

theorem pw_pow (hK : 1 ≤ K) (ht : 1 ≤ t) (a b : ℝ) (k : ℕ) :
    pw K t a b ^ k = pw K t (a * k) (b * k) := by
  rw [← ENNReal.rpow_natCast, pw_rpow hK ht a b (Nat.cast_nonneg k)]

end HDHC.CompactK10
