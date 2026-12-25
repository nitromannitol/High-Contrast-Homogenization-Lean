import HDHCPlane.Proofs.Input.CorrectorEnergy
import HDHCPlane.Proofs.Input.Data
import HDHCPlane.Proofs.Input.HomogenizedMatrix

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

namespace HDHC.Plane

theorem Data.proof : Data.Stmt :=
  Data.proof_of CorrectorEnergy.proof HomogenizedMatrix.proof

end HDHC.Plane
