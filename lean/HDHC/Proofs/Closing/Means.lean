module

public import HDHC.Proofs.Closing.Costs
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.AssemblyTrialLoads
public import HDHC.Proofs.Compact.CellSamples
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.DifferenceCost
public import HDHC.Proofs.Compact.FieldBounds
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.LowerLevelMeans
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Walk.Closing

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem LowerLevelMeans.proof : LowerLevelMeans.Stmt :=
  LowerLevelMeans.proof_of LowerLevelLoads.proof CellSamples.proof LevelDecay.proof
    FieldRegularity.proof

theorem DifferenceCost.proof : DifferenceCost.Stmt :=
  DifferenceCost.proof_of LevelDecay.proof FieldRegularity.proof FieldBounds.proof
    KernelDerivative.proof LowerLevelMeans.proof MeanPotential.proof

theorem TrialLoads.proof : TrialLoads.Stmt :=
  trialLoads_of RandomLoads.proof DifferenceCost.proof PotentialPrice.proof PotentialMoments.proof
    FieldRegularity.proof FieldBounds.proof LevelDecay.proof MeanComparison.proof

end HDHC
