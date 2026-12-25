import HDHCPlane.Proofs.Boundary.BoundaryTerms
import HDHCPlane.Proofs.Boundary.Splitting
import HDHCPlane.Proofs.Iteration.Base
import HDHCPlane.Proofs.Iteration.Mean
import HDHCPlane.Proofs.Iteration.Orthogonality
import HDHCPlane.Proofs.Iteration.Oscillation
import HDHCPlane.Proofs.Kernel.AverageBounds
import HDHCPlane.Proofs.Kernel.AverageMeasurable
import HDHCPlane.Proofs.Kernel.AverageStationary
import HDHCPlane.Proofs.Kernel.Growth
import HDHCPlane.Proofs.Kernel.Localization

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

namespace HDHC.Plane

theorem BoundaryTerms.proof : BoundaryTerms.Stmt :=
  BoundaryTerms.proof_of Growth.proof

theorem Splitting.proof : Splitting.Stmt :=
  Splitting.proof_of Growth.proof

theorem Localization.proof : Localization.Stmt :=
  Localization.proof_of AverageBounds.proof Growth.proof

theorem AverageMeasurable.proof : AverageMeasurable.Stmt :=
  AverageMeasurable.proof_of Growth.proof Localization.proof

theorem Base.proof : Base.Stmt :=
  Base.proof_of AverageMeasurable.proof

theorem Mean.proof : Mean.Stmt :=
  Mean.proof_of Growth.proof AverageStationary.proof AverageMeasurable.proof

theorem Oscillation.proof : Oscillation.Stmt :=
  Oscillation.proof_of AverageMeasurable.proof

theorem Orthogonality.proof : Orthogonality.Stmt :=
  Orthogonality.proof_of Oscillation.proof Growth.proof AverageStationary.proof
    AverageMeasurable.proof

end HDHC.Plane
