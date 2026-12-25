module

public import HDHC.Defs.Walk.Environment
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Monomials `B ^ a * r ^ β` in `[0, ∞]`

Bookkeeping for `StrictGain.Stmt`. All constants of the proof are powers of `B = 2KU ≥ 2`, and all
estimates are powers of the side `r ≥ 1`.
-/

public section

open scoped ENNReal

namespace HDHC.StrictGain

variable {B r a a' b b' : ℝ}

/-- The number `B ^ a * r ^ b` in `[0, ∞]`. -/
@[expose] noncomputable def mon (B r a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (B ^ a * r ^ b)

theorem mon_mul (hB : 2 ≤ B) (hr : 1 ≤ r) :
    mon B r a b * mon B r a' b' = mon B r (a + a') (b + b') := by
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < r := by linarith
  rw [mon, mon, mon, ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hB0, Real.rpow_add hr0]
  ring_nf

theorem mon_mono (hB : 2 ≤ B) (hr : 1 ≤ r) (ha : a ≤ a') (hb : b ≤ b') :
    mon B r a b ≤ mon B r a' b' := by
  have hB1 : 1 ≤ B := by linarith
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB1 ha)
    (Real.rpow_le_rpow_of_exponent_le hr hb) (by positivity) (by positivity))

theorem mon_add_self (hB : 2 ≤ B) (hr : 1 ≤ r) :
    mon B r a b + mon B r a b ≤ mon B r (a + 1) b := by
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < r := by linarith
  have h : 0 ≤ B ^ a * r ^ b := by positivity
  rw [mon, mon, ← ENNReal.ofReal_add h h, Real.rpow_add hB0, Real.rpow_one]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

theorem mon_add (hB : 2 ≤ B) (hr : 1 ≤ r) {c d : ℝ} (h1 : a ≤ c) (h2 : a' ≤ c) (h3 : b ≤ d)
    (h4 : b' ≤ d) : mon B r a b + mon B r a' b' ≤ mon B r (c + 1) d :=
  (add_le_add (mon_mono hB hr h1 h3) (mon_mono hB hr h2 h4)).trans (mon_add_self hB hr)

/-- A sum of two bounds. -/
theorem add_le_mon (hB : 2 ≤ B) (hr : 1 ≤ r) {X Y e : ℝ≥0∞} {c d : ℝ} (hX : X ≤ mon B r a b * e)
    (hY : Y ≤ mon B r a' b' * e) (h1 : a ≤ c) (h2 : a' ≤ c) (h3 : b ≤ d) (h4 : b' ≤ d) :
    X + Y ≤ mon B r (c + 1) d * e := by
  refine (add_le_add hX hY).trans ?_
  rw [← add_mul]
  exact mul_le_mul_left (mon_add hB hr h1 h2 h3 h4) _

/-- A product of two bounds, the second with the factor `e`. -/
theorem mul_le_mon (hB : 2 ≤ B) (hr : 1 ≤ r) {X Y e : ℝ≥0∞} (hX : X ≤ mon B r a b)
    (hY : Y ≤ mon B r a' b' * e) : X * Y ≤ mon B r (a + a') (b + b') * e := by
  refine (mul_le_mul' hX hY).trans_eq ?_
  rw [← mul_assoc, mon_mul hB hr]

theorem mul_le_mon' (hB : 2 ≤ B) (hr : 1 ≤ r) {X Y : ℝ≥0∞} (hX : X ≤ mon B r a b)
    (hY : Y ≤ mon B r a' b') : X * Y ≤ mon B r (a + a') (b + b') :=
  (mul_le_mul' hX hY).trans_eq (mon_mul hB hr)

theorem ofReal_le_mon {x : ℝ} (h : x ≤ B ^ a * r ^ b) : ENNReal.ofReal x ≤ mon B r a b :=
  ENNReal.ofReal_le_ofReal h

/-- A number below `2 ^ k` is a monomial. -/
theorem ofReal_le_mon_const (hB : 2 ≤ B) {x : ℝ} {k : ℕ} (h : x ≤ 2 ^ k) :
    ENNReal.ofReal x ≤ mon B r k 0 := by
  refine ofReal_le_mon (h.trans ?_)
  rw [Real.rpow_zero, mul_one, Real.rpow_natCast]
  exact pow_le_pow_left₀ zero_le_two hB k

theorem mon_rpow (hB : 2 ≤ B) (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    mon B r a b ^ t = mon B r (a * t) (b * t) := by
  have hB0 : 0 ≤ B := by linarith
  have hr0 : 0 ≤ r := by linarith
  rw [mon, mon, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hB0, Real.rpow_mul hr0]

/-- A power of a smaller base. -/
theorem rpow_le_base_rpow {x c : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ B) : x ^ c ≤ B ^ |c| :=
  (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self c)).trans
    (Real.rpow_le_rpow (by linarith) h2 (abs_nonneg c))

/-- A loss factor at the time `r` is a monomial. -/
theorem lossFactor_le_mon {K c δ : ℝ} (hK : 1 ≤ 2 * K) (hKB : 2 * K ≤ B) (hr : 1 ≤ r) :
    lossFactor K r c δ ≤ mon B r |c| δ :=
  ofReal_le_mon (mul_le_mul_of_nonneg_right (rpow_le_base_rpow hK hKB) (by positivity))

/-- Jensen's inequality for the average over a finite set. -/
theorem rpow_average_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) :
    ((s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, f i ^ p := by
  have h1 : ∑ _i ∈ s, (s.card : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (ENNReal.natCast_ne_top _)
  have h2 := ENNReal.rpow_arith_mean_le_arith_mean_rpow s (fun _ => (s.card : ℝ≥0∞)⁻¹) f h1 hp
  rwa [← Finset.mul_sum, ← Finset.mul_sum] at h2

end HDHC.StrictGain
