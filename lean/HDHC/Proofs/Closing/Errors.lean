module

public import HDHC.Proofs.Closing.Costs
public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.AssemblyDescent
public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.AssemblyStart
public import HDHC.Proofs.Compact.AssemblyStep
public import HDHC.Proofs.Compact.AssemblyTrialErrors
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Proofs.Compact.FieldBounds
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.LocalPriceMeans
public import HDHC.Proofs.Compact.LocalPrices
public import HDHC.Proofs.Compact.ResidualVoltage
public import HDHC.Proofs.Compact.StartFirstMoment
public import HDHC.Proofs.ThreeStart.StartCompact
public import HDHC.Proofs.Walk.Closing

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem CompactStart.proof : CompactStart.Stmt :=
  compactStart_of CompactOneRadius.proof StartFirstMoment.proof FlatPriceMoments.proof
    MomentAmplification.proof

theorem CompactStartFour.proof : CompactStartFour.Stmt :=
  compactStartFour_of CompactStart.proof FlatFour.proof LevelDecay.proof

theorem TrialErrors.proof : TrialErrors.Stmt :=
  trialErrors_of DifferenceCost.proof PotentialPrice.proof PotentialMoments.proof FaceValues.proof
    ResidualVoltage.proof FieldRegularity.proof FieldBounds.proof LevelDecay.proof
    MeanComparison.proof

theorem StartCompact.proof : StartCompact.Stmt :=
  StartCompact.proof_of CompactStart.proof

theorem FirstMomentSmaller.proof : FirstMomentSmaller.Stmt :=
  firstMomentSmaller_of LocalPrices.proof CutCorrection.proof LocalPriceMeans.proof
    TrialErrors.proof TrialLoads.proof LevelDecay.proof MeanComparison.proof

theorem CompactStep.proof : CompactStep.Stmt :=
  compactStep_of ChainExistence.proof CompactOneRadius.proof FirstMomentSmaller.proof
    PreliminaryMoments.proof MomentAmplification.proof

theorem CompactDescent.proof : CompactDescent.Stmt :=
  compactDescent_of CompactMono.proof CompactStep.proof

end HDHC
