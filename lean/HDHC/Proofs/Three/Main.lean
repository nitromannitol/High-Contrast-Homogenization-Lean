module

public import HDHC.Proofs.Cube.Contrast
public import HDHC.Proofs.Foundation.Closing

/-!
# Theorem `t:three` from the surface estimate
-/

@[expose] public section

namespace HDHC

/-- AC21: the surface estimate for `d = 3` and T1.1-ξ with `ξ = 1 + ε` give Theorem `t:three`. -/
theorem UpperBoundThree_of (h : SurfaceToContrast.Stmt) (hs : SurfaceEstimateThree.Stmt) :
    UpperBoundThree.Stmt :=
  UpperBoundThree.proof_of (ContrastBoundThree_of h hs)

end HDHC
