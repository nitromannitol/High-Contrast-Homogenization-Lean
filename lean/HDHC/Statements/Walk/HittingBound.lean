module

public import HDHC.Defs.Walk.Chain

/-!
# The probability to hit a set
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- For a function `h` with `h = 1` on `D` and `h 𝖠h ≥ 0`, the walk from `x` hits `D` before it is
killed with probability at most `h(x)² + t R_t(2 Γ(h) / m)(x)`, and the sum of these probabilities
over the starts with the mass is at most `‖h‖²_m + 2 t E(h)`. The plates and the equilibrium
functions (`EquilibriumFunction`) are instances. The paper has in addition `0 ≤ h ≤ 1` and finite
support; both are not needed, and `IsPlateFamily` does not give the second. -/
def HittingBound.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    ∀ (D : Set V) (h : V → ℝ), (∀ x ∈ D, h x = 1) →
      (∀ x, 0 ≤ h x * W.net.op h x) →
      (∀ x, W.prob x {l | ∃ y ∈ WalkPath.positions x l, y ∈ D} ≤
        ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal W.time *
          W.lresolvent (fun y => ENNReal.ofReal (2 * W.net.gamma h y / W.mass y)) x) ∧
      ∑' x, ENNReal.ofReal (W.mass x) * W.prob x {l | ∃ y ∈ WalkPath.positions x l, y ∈ D} ≤
        massNormSq W.mass h + ENNReal.ofReal (2 * W.time) * W.net.energySum h

end HDHC
