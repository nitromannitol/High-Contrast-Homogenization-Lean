import HDHC.Proofs.Foundation.Closing
import HDHCPlane.Proofs.Boundary.Cutoffs
import HDHCPlane.Proofs.Boundary.InteriorTerm
import HDHCPlane.Proofs.Closing.First
import HDHCPlane.Proofs.Closing.Kernels
import HDHCPlane.Proofs.ContrastBound
import HDHCPlane.Proofs.Cube.Euler
import HDHCPlane.Proofs.Cube.Ohm
import HDHCPlane.Proofs.Input.MeanBound
import HDHCPlane.Proofs.Input.TransposedLaw

/-!
# The theorem for the plane

For `d = 2` the contrast satisfies `Θ_L - 1 ≤ C Π^{p_*} / L` and `L_σ ≤ C Π^{p_*} / σ`, with `p_*(γ)
≥ 1` and `C(γ, K) < ∞`. The input is Theorem D of Armstrong, Kuusi and Loher, from
`HighContrastHomogenization`.
-/

namespace HDHC

/-- The bound of `Θ_L` in the plane. -/
theorem ContrastBoundPlane.proof : ContrastBoundPlane.Stmt :=
  Plane.ContrastBoundPlane.of_statements Plane.Data.proof Plane.MeanBound.proof
    Plane.TransposedLaw.proof Plane.Ohm.proof Plane.Euler.proof Plane.Cutoffs.proof
    Plane.Splitting.proof Plane.BoundaryTerms.proof Plane.InteriorTerm.proof

/-- Theorem `t:plane`, the upper bound for `d = 2`. -/
theorem UpperBoundPlane.proof : UpperBoundPlane.Stmt :=
  UpperBoundPlane.proof_of ContrastBoundPlane.proof

end HDHC
