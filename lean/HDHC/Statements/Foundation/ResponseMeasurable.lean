module

public import HDHC.Defs.Foundation

/-!
# `A(Q)` is determined measurably by the field in `Q`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Every entry of `A(Q)` is measurable for the σ-field of the restriction of the field to the open
cube `Q`. -/
def ResponseMeasurable.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (Q : Cube d), 0 < Q.side → ∀ α β : BlockCoord d,
    Measurable[coeffSigma d Q.toSet]
      fun a : CoeffSpace d => blockMatEntry (responseMatrix Q.toSet a.field) α β

end HDHC
