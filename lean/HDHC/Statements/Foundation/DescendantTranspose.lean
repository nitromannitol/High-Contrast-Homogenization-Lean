module

public import HDHC.Defs.FoundationMaps

/-!
# The descendant bound for the transposed field
-/

@[expose] public section

namespace HDHC

/-- The bound (2.1) for `𝐚` on `Q` gives the same bound for `𝐚ᵀ`, with the same constants. -/
def DescendantTranspose.Stmt : Prop :=
  ∀ (d : ℕ) (γ D h : ℝ) (Q : Cube d) (a : CoeffSpace d), 0 < Q.side →
    HasDescendantBound γ D h Q a → HasDescendantBound γ D h Q (transposeCoeff a)

end HDHC
