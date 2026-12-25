module

public import HDHC.Defs.FoundationMaps

/-!
# The descendant bound on a smaller cube, in its own units

D2.3 (scaling).
-/

@[expose] public section

namespace HDHC

/-- If `𝐚` has the bound (2.1) with the factor `D` on the cube `c + r Q`, then `x ↦ 𝐚(c + r x)` has
it with the factor `D r^{-γ}` on `Q`. With a unit cell `Q` and a descendant `c + r Q` of side `r`
this is the scaling of `Bd`. -/
def DescendantDilation.Stmt : Prop :=
  ∀ (d : ℕ) (γ D h : ℝ) (Q : Cube d) (c : Vec d) (r : ℝ) (hr : 0 < r) (a : CoeffSpace d),
    0 < Q.side → HasDescendantBound γ D h (Q.affineImage c r) a →
      HasDescendantBound γ (D * r ^ (-γ)) h Q (dilateCoeff c r hr a)

end HDHC
