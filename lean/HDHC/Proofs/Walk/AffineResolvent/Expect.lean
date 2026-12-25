module

public import HDHC.Defs.Walk.SanityChain
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Real expectations of the killed walk

Helpers of packet W7: a bound of `𝔼_x |Φ|` in `[0, ∞]` gives absolute convergence and a bound of
`𝔼_x Φ`; one lifetime is the plain expectation.
-/

public section

open scoped ENNReal

namespace HDHC.WalkW7

variable {ι V : Type*} {W : KilledWalk ι V}

theorem summable_pathWeight_mul {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h : W.lexpect x (fun l => ENNReal.ofReal |Φ l|) ≠ ∞) :
    Summable fun l => (W.pathWeight x l).toReal * Φ l := by
  refine Summable.of_abs ?_
  refine (ENNReal.summable_toReal h).congr fun l => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]

theorem abs_expect_le (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : W.lexpect x (fun l => ENNReal.ofReal |Φ l|) ≤ ENNReal.ofReal B) :
    |W.expect x Φ| ≤ B := by
  have htop : W.lexpect x (fun l => ENNReal.ofReal |Φ l|) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs := (summable_pathWeight_mul htop).abs
  have hw : ∀ l, W.pathWeight x l ≠ ∞ := fun l =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum l).trans_eq (KilledWalk.tsum_pathWeight hW x))
  have h1 := norm_tsum_le_tsum_norm (f := fun l => (W.pathWeight x l).toReal * Φ l) hs
  have h2 : ∑' l, ‖(W.pathWeight x l).toReal * Φ l‖ =
      (W.lexpect x fun l => ENNReal.ofReal |Φ l|).toReal := by
    rw [KilledWalk.lexpect, ENNReal.tsum_toReal_eq fun l =>
      ENNReal.mul_ne_top (hw l) ENNReal.ofReal_ne_top]
    refine tsum_congr fun l => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← Real.norm_eq_abs, KilledWalk.expect]
  refine h1.trans (h2.le.trans ?_)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hB).le

theorem tsum_toReal_pathWeight (hW : W.IsAdmissible) (x : V) :
    ∑' l, (W.pathWeight x l).toReal = 1 := by
  have h := KilledWalk.tsum_pathWeight hW x
  rw [← ENNReal.tsum_toReal_eq fun l => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum l).trans_eq h), h, ENNReal.toReal_one]

theorem summable_toReal_pathWeight (hW : W.IsAdmissible) (x : V) :
    Summable fun l => (W.pathWeight x l).toReal :=
  ENNReal.summable_toReal (by rw [KilledWalk.tsum_pathWeight hW x]; exact ENNReal.one_ne_top)

/-- A constant can be taken out of an expectation. -/
theorem expect_sub_const (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (hΦ : W.lexpect x (fun l => ENNReal.ofReal |Φ l|) ≠ ∞) (c : ℝ) :
    W.expect x (fun l => Φ l - c) = W.expect x Φ - c := by
  simp only [KilledWalk.expect, mul_sub]
  rw [Summable.tsum_sub (summable_pathWeight_mul hΦ)
    ((summable_toReal_pathWeight hW x).mul_right c), tsum_mul_right,
    tsum_toReal_pathWeight hW, one_mul]

/-- One lifetime is the plain expectation. -/
theorem lexpectLifetimes_one (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes 1 x Φ = W.lexpect x Φ := by
  rw [KilledWalk.lexpectLifetimes, tsum_list, KilledWalk.lexpect]
  simp only [KilledWalk.lifetimesWeight, zero_mul, zero_add]
  refine tsum_congr fun l => ?_
  rw [tsum_list]
  simp [KilledWalk.lifetimesWeight]

end HDHC.WalkW7
