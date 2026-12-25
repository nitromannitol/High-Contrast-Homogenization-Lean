module

public import HDHC.Defs.Walk.Chain

/-!
# The weights on killed paths are probabilities
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- For an admissible walk the weights of the killed paths from `x` have sum one, and so have the
weights of `q` successive lifetimes. -/
def WalkPathLaw.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    ∀ x : V, ∑' l, W.pathWeight x l = 1 ∧ ∀ q : ℕ, ∑' L, W.lifetimesWeight q x L = 1

end HDHC
