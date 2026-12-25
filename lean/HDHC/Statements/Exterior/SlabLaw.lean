module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The slabs are independent
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- Two cells outside the gaps at distance at most `r₀` are in the same slab, and for `r₀ ≥ 2` the
slabs are independent: `|v · x| ≤ 2 |x|_∞`, and cells of two slabs differ by more than `2 r₀` in the
direction `v`. The law has range two. -/
def SlabLaw.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ C : ThinCut D, 2 ≤ C.r₀ →
        (∀ z z' : D.CutIndex C.lam C.r₀, latticeSize (z.1 - z'.1) ≤ C.r₀ → C.slab z = C.slab z') ∧
        IsBlockLaw (S := fun _ => S) C.near C.slab C.law

end HDHC
