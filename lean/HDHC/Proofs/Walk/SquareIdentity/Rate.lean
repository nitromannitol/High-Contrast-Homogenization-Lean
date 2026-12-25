module

public import HDHC.Defs.Walk.Chain

/-!
# The carré-du-champ of a regular rate network

Helper for the square identity (5.9), and for every estimate with `Γ_L(h)`: the sums at one terminal
are finite, `Γ_L(h) ≥ 0`, `Γ_L(h) = h L h - ½ L(h²)`, and the transpose of a regular network is
regular.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {ι V : Type*} {L : RateNetwork ι V}

theorem summable_rate_mul (h : L.IsRegular) (x : V) (f : ι × V → ℝ) :
    Summable fun e : ι × V => (L.rate e.1 x e.2 : ℝ) * f e := by
  refine summable_of_hasFiniteSupport ((h.finite_out x).subset fun e he => ?_)
  refine fun h0 => he ?_
  simp [h0]

theorem rate_gamma_nonneg (h : V → ℝ) (x : V) : 0 ≤ L.gamma h x :=
  mul_nonneg (by norm_num)
    (tsum_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))

/-- `Γ_L(h) = h L h - ½ L(h²)`. -/
theorem gamma_eq_op (hL : L.IsRegular) (h : V → ℝ) (x : V) :
    L.gamma h x = h x * L.op h x - 1 / 2 * L.op (fun y => h y ^ 2) x := by
  rw [RateNetwork.gamma, RateNetwork.op, RateNetwork.op, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left, ← Summable.tsum_sub ((summable_rate_mul hL x _).mul_left _)
      ((summable_rate_mul hL x _).mul_left _)]
  exact tsum_congr fun e => by ring

theorem isRegular_transpose (h : L.IsRegular) : L.transpose.IsRegular where
  finite_out := h.finite_in
  finite_in := h.finite_out
  rate_self := h.rate_self
  balance x := (h.balance x).symm

end WalkW5

end HDHC
