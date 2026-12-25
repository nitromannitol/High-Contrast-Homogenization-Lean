import HDHCPlane.Proofs.Closing.Kernels
import HDHCPlane.Proofs.Iteration.Averaging
import HDHCPlane.Proofs.Iteration.Comparison
import HDHCPlane.Proofs.Iteration.Decay

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

namespace HDHC.Plane

theorem Averaging.proof : Averaging.Stmt :=
  Averaging.proof_of Comparison.proof

theorem Step.proof : Step.Stmt :=
  Step.of_statements Averaging.proof Orthogonality.proof Base.proof

theorem Decay.proof : Decay.Stmt :=
  Decay.of_statements Step.proof Base.proof

end HDHC.Plane
