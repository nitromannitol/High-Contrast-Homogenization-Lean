module

public import HDHC.Defs.Foundation

/-!
# `A(Q)` under translation and dilation of space
-/

@[expose] public section

namespace HDHC

/-- `A(c + r Q)` for the field `𝐚` is `A(Q)` for the field `x ↦ 𝐚(c + r x)`, for real shifts `c`
and `r > 0`. This is a statement on functions; no ellipticity is needed. -/
def ResponseDilation.Stmt : Prop :=
  ∀ (d : ℕ) (a : CoeffField d) (Q : Cube d) (c : Vec d) (r : ℝ), 0 < r →
    (∀ b : BlockVec d, responseForm (Q.affineImage c r).toSet a b =
      responseForm Q.toSet (fun x => a (c + r • x)) b) ∧
    responseMatrix (Q.affineImage c r).toSet a =
      responseMatrix Q.toSet (fun x => a (c + r • x))

end HDHC
