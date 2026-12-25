module

public import HDHC.Defs.Foundation

/-!
# Subadditivity over triadic descendants
-/

@[expose] public section

namespace HDHC

/-- `A(Q)` is at most the average of `A` over the `3^d` cubes obtained by trisecting every side.
Iterating gives every generation of descendants. -/
def ResponseTrisection.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffSpace d) (Q : Cube d), 0 < Q.side → ∀ b : BlockVec d,
    responseForm Q.toSet a.field b ≤
      ((3 : ℝ) ^ d)⁻¹ * ∑ e : Fin d → Fin 3, responseForm (Q.third e).toSet a.field b

end HDHC
