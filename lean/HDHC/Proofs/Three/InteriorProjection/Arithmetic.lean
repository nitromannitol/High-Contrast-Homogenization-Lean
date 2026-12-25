module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Products of powers of `2K` and `T`

Helpers for `InteriorProjection.Stmt`: bounds `0 ≤ f ≤ w^x T^y`, which are stable under products,
roots and sums, and the logarithm of a number that is polynomial in `T`.
-/

@[expose] public section

namespace HDHC.H7

/-- `0 ≤ f ≤ w^x T^y`. -/
structure PowBd (w T f x y : ℝ) : Prop where
  nonneg : 0 ≤ f
  le : f ≤ w ^ x * T ^ y

/-- A constant is at most a power of `w ≥ 2`. -/
theorem const_le_rpow {w c : ℝ} (hw : 2 ≤ w) (hc : 0 ≤ c) : c ≤ w ^ (c + 1) := by
  have h1 : c ≤ (2 : ℝ) ^ ⌈c⌉₊ := by
    refine (Nat.le_ceil c).trans ?_
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : (2 : ℝ) ^ ⌈c⌉₊ ≤ (2 : ℝ) ^ (c + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hc).le
  exact h1.trans (h2.trans (Real.rpow_le_rpow (by norm_num) hw (by linarith)))

variable {w T f g x y x' y' : ℝ}

theorem PowBd.const (hw : 2 ≤ w) {c : ℝ} (hc : 0 ≤ c) : PowBd w T c (c + 1) 0 :=
  ⟨hc, by rw [Real.rpow_zero, mul_one]; exact const_le_rpow hw hc⟩

theorem PowBd.base (hw : 0 ≤ w) (z : ℝ) : PowBd w T (w ^ z) z 0 :=
  ⟨Real.rpow_nonneg hw _, by rw [Real.rpow_zero, mul_one]⟩

theorem PowBd.time (hT : 0 ≤ T) (z : ℝ) : PowBd w T (T ^ z) 0 z :=
  ⟨Real.rpow_nonneg hT _, by rw [Real.rpow_zero, one_mul]⟩

theorem PowBd.mul (hw : 0 < w) (hT : 0 < T) (hf : PowBd w T f x y) (hg : PowBd w T g x' y') :
    PowBd w T (f * g) (x + x') (y + y') := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg, ?_⟩
  refine (mul_le_mul hf.le hg.le hg.nonneg (hf.nonneg.trans hf.le)).trans_eq ?_
  rw [Real.rpow_add hw, Real.rpow_add hT]
  ring

theorem PowBd.pow (hw : 0 ≤ w) (hT : 0 ≤ T) (hf : PowBd w T f x y) (k : ℕ) :
    PowBd w T (f ^ k) (x * k) (y * k) := by
  refine ⟨pow_nonneg hf.nonneg _, ?_⟩
  refine (pow_le_pow_left₀ hf.nonneg hf.le k).trans_eq ?_
  rw [mul_pow, Real.rpow_mul_natCast hw, Real.rpow_mul_natCast hT]

theorem PowBd.sqrt (hw : 0 ≤ w) (hT : 0 ≤ T) (hf : PowBd w T f x y) :
    PowBd w T (√f) (x / 2) (y / 2) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨?_, ?_⟩⟩
  · exact mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hT _)
  · refine hf.le.trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hw, ← Real.rpow_mul_natCast hT]
    congr 2 <;> ring

theorem PowBd.mono (hw : 1 ≤ w) (hT : 1 ≤ T) (hf : PowBd w T f x y) (hx : x ≤ x')
    (hy : y ≤ y') : PowBd w T f x' y' :=
  ⟨hf.nonneg, hf.le.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hw hx)
    (Real.rpow_le_rpow_of_exponent_le hT hy) (Real.rpow_nonneg (zero_le_one.trans hT) _)
    (Real.rpow_nonneg (zero_le_one.trans hw) _))⟩

theorem PowBd.of_le (hf : PowBd w T f x y) (h0 : 0 ≤ g) (h : g ≤ f) : PowBd w T g x y :=
  ⟨h0, h.trans hf.le⟩

theorem PowBd.add (hw : 2 ≤ w) (hT : 1 ≤ T) (hf : PowBd w T f x y) (hg : PowBd w T g x' y') :
    PowBd w T (f + g) (max x x' + 1) (max y y') := by
  have hw1 : 1 ≤ w := by linarith
  have h1 := (hf.mono hw1 hT (le_max_left x x') (le_max_left y y')).le
  have h2 := (hg.mono hw1 hT (le_max_right x x') (le_max_right y y')).le
  refine ⟨add_nonneg hf.nonneg hg.nonneg, ?_⟩
  rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h3 : 0 ≤ w ^ max x x' * T ^ max y y' :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have h4 := mul_le_mul_of_nonneg_left hw h3
  linarith [show w ^ max x x' * w * T ^ max y y' = w ^ max x x' * T ^ max y y' * w by ring]

/-- The logarithm of a number that is at most a power of `T`. -/
theorem clog_le {N : ℕ} {c Y T ε : ℝ} (hc : 1 ≤ c) (hY : 0 ≤ Y) (hT : 1 ≤ T) (hε : 0 < ε)
    (hN : (N : ℝ) ≤ c * T ^ Y) :
    (Nat.clog 2 N : ℝ) + 2 ≤ (4 + 2 * c + 2 * Y / ε) * T ^ ε := by
  have hT0 : 0 < T := by linarith
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  have hYε : 0 ≤ 2 * Y / ε := by positivity
  have key : (Nat.clog 2 N : ℝ) ≤ 1 + 2 * c + 2 * Y / ε * T ^ ε := by
    rcases Nat.lt_or_ge 1 N with h1 | h1
    swap
    · rw [Nat.clog_of_right_le_one h1, Nat.cast_zero]
      have : 0 ≤ 2 * Y / ε * T ^ ε := mul_nonneg hYε (by linarith)
      linarith
    have h2 := Nat.pow_pred_clog_lt_self (b := 2) one_lt_two h1
    have h3 : (2 : ℝ) ^ (Nat.clog 2 N).pred < c * T ^ Y := lt_of_lt_of_le (by exact_mod_cast h2) hN
    have h4 := Real.log_lt_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hT0 _).ne',
      Real.log_rpow hT0] at h4
    have h5 : Real.log c ≤ c := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h6 : Y * Real.log T ≤ Y * (T ^ ε / ε) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hT0.le hε) hY
    have h7 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have h8 : ((Nat.clog 2 N).pred : ℝ) * (1 / 2) ≤ c + Y * (T ^ ε / ε) :=
      (mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)).trans
        (h4.le.trans (add_le_add h5 h6))
    have h9 : (Nat.clog 2 N : ℝ) ≤ (Nat.clog 2 N).pred + 1 := by
      exact_mod_cast (show Nat.clog 2 N ≤ (Nat.clog 2 N).pred + 1 by
        rw [Nat.pred_eq_sub_one]; omega)
    have h10 : 2 * Y / ε * T ^ ε = 2 * (Y * (T ^ ε / ε)) := by ring
    rw [h10]
    linarith
  have h11 : (3 + 2 * c) * 1 ≤ (3 + 2 * c) * T ^ ε :=
    mul_le_mul_of_nonneg_left hTε (by linarith)
  nlinarith [hTε]

end HDHC.H7
