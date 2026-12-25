module

public import HDHC.Defs.Foundation

/-!
# `A(Q)` in the units of Section 2
-/

@[expose] public section

namespace HDHC

/-- For `t > 0` and a constant skew matrix `H`, the field `t (𝐚 - H)` has
`A(Q)[(p, q)]` equal to `t` times the value for `𝐚` at the load `(p, t⁻¹ q + H p)`. -/
def ResponseRescaling.Stmt : Prop :=
  ∀ (d : ℕ) (a : CoeffSpace d) (Q : Cube d) (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (p q : Vec d),
    responseForm Q.toSet (rescaleCoeff t ht H hH a).field (p, q) =
      t * responseForm Q.toSet a.field (p, t⁻¹ • q + matVecMul H p)

end HDHC
