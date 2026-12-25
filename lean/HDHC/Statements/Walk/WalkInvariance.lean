module

public import HDHC.Defs.Walk.Chain

/-!
# Invariance of the mass and reversal of paths
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- The mass is invariant, and the path measure with the starting mass `m` is mapped to that of the
reversed walk by the reversal of paths. All functions have values in `[0, ∞]`, so no integrability
is needed; the last clause is the duality for real functions, with absolute convergence as
hypothesis. -/
def WalkInvariance.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    (∀ g : V → ℝ≥0∞,
      ∑' x, ENNReal.ofReal (W.mass x) * W.lresolvent g x = ∑' x, ENNReal.ofReal (W.mass x) * g x) ∧
    (∀ g : V → ℝ≥0∞,
      ∑' x, ENNReal.ofReal (W.mass x) *
          W.lexpect x (fun l => ((WalkPath.positions x l).map g).sum) =
        ENNReal.ofReal ((W.clock + 1 / W.time) * W.time) *
          ∑' x, ENNReal.ofReal (W.mass x) * g x) ∧
    (∀ Φ : V → List (WalkStep ι V) → ℝ≥0∞,
      ∑' x, ENNReal.ofReal (W.mass x) * W.lexpect x (Φ x) =
        ∑' x, ENNReal.ofReal (W.mass x) *
          W.transpose.lexpect x fun l => Φ (WalkPath.endpoint x l) (WalkPath.reverse x l)) ∧
    (∀ (q : ℕ) (Φ : V → List (WalkStep ι V) → ℝ≥0∞),
      ∑' x, ENNReal.ofReal (W.mass x) * W.lexpectLifetimes q x (Φ x) =
        ∑' x, ENNReal.ofReal (W.mass x) *
          W.transpose.lexpectLifetimes q x fun l =>
            Φ (WalkPath.endpoint x l) (WalkPath.reverse x l)) ∧
    (∀ g g' : V → ℝ≥0∞,
      ∑' x, ENNReal.ofReal (W.mass x) * (W.lresolvent g x * g' x) =
        ∑' x, ENNReal.ofReal (W.mass x) * (g x * W.transpose.lresolvent g' x)) ∧
    ∀ g g' : V → ℝ,
      ∑' x, ENNReal.ofReal (W.mass x) *
          (ENNReal.ofReal |g x| * W.transpose.lresolvent (fun y => ENNReal.ofReal |g' y|) x) < ∞ →
        Summable (fun x => W.mass x * (W.resolvent g x * g' x)) ∧
        Summable (fun x => W.mass x * (g x * W.transpose.resolvent g' x)) ∧
        ∑' x, W.mass x * (W.resolvent g x * g' x) =
          ∑' x, W.mass x * (g x * W.transpose.resolvent g' x)

end HDHC
