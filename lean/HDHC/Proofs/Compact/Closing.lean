module

public import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
public import HDHC.Proofs.Compact.CompactMono
public import HDHC.Proofs.Compact.CompactOneRadius
public import HDHC.Proofs.Compact.CutCorrection
public import HDHC.Proofs.Compact.FieldBounds
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Compact.LocalMinimum
public import HDHC.Proofs.Compact.MomentAmplification
public import HDHC.Proofs.Compact.PotentialMoments
public import HDHC.Proofs.Compact.SmoothLoads
public import HDHC.Statements.Compact.LevelEnvironment

/-!
# Sections 7 and 8: statements proved without hypotheses

Each theorem `X.proof` applies a proof of `X.Stmt` to the proofs of its inputs.
-/

public section

namespace HDHC

theorem LevelEnvironment.proof : LevelEnvironment.Stmt := CompactK1.levelEnvironment

theorem CompactOneRadius.proof : CompactOneRadius.Stmt :=
  CompactOneRadius.proof_of LocalMinimum.proof

theorem MomentAmplification.proof : MomentAmplification.Stmt :=
  MomentAmplification.proof_of LocalMinimum.proof

theorem CompactMono.proof : CompactMono.Stmt :=
  CompactMono.proof_of LocalMinimum.proof

theorem PotentialMoments.proof : PotentialMoments.Stmt :=
  PotentialMoments.proof_of FieldBounds.proof FieldRegularity.proof KernelDerivative.proof

theorem SmoothLoads.proof : SmoothLoads.Stmt :=
  SmoothLoads.proof_of LocalMinimizer.proof

theorem CutCorrection.proof : CutCorrection.Stmt :=
  CutCorrection.proof_of FieldRegularity.proof

end HDHC
