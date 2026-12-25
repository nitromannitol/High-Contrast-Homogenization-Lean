module

public import HDHC.Proofs.Closing.Cells
public import HDHC.Proofs.Closing.Errors
public import HDHC.Proofs.Closing.Grid
public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Closing.Oscillation
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Three.ChangeIdentity
public import HDHC.Proofs.Three.Compact
public import HDHC.Proofs.Three.CorrectedObservation
public import HDHC.Proofs.Three.EllipsoidChange
public import HDHC.Proofs.Three.EllipsoidDecay
public import HDHC.Proofs.Three.GainOneLength
public import HDHC.Proofs.Three.GainThree
public import HDHC.Proofs.Three.LongRecord
public import HDHC.Proofs.Three.LongWaves
public import HDHC.Proofs.Three.MassTestVariance
public import HDHC.Proofs.Three.SampleComponents
public import HDHC.Proofs.Three.SlopeCorrection
public import HDHC.Proofs.Three.SmoothedVoltage
public import HDHC.Proofs.Three.TestMoments
public import HDHC.Proofs.Three.TransferPair
public import HDHC.Proofs.Three.TripRegion
public import HDHC.Proofs.Three.TripVolume
public import HDHC.Proofs.Three.UnitTestVariance

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem EllipsoidChange.proof : EllipsoidChange.Stmt :=
  EllipsoidChange_of CorrectedObservation.proof SmoothedVoltage.proof SlopeCorrection.proof
    TransferPair.proof ChangeIdentity.proof

theorem LongRecordProjection.proof : LongRecordProjection.Stmt :=
  LongRecordProjection_of EllipsoidChange.proof TripExit.proof TripRegion.proof TripVolume.proof
    TestMoments.proof

theorem MassTestVariance.proof : MassTestVariance.Stmt :=
  MassTestVariance.proof_of LongRecordProjection.proof

theorem UnitTestVariance.proof : UnitTestVariance.Stmt :=
  UnitTestVariance.proof_of LongRecordProjection.proof

theorem EllipsoidDecay.proof : EllipsoidDecay.Stmt :=
  EllipsoidDecay.proof_of StationaryOscillation.proof MassTestVariance.proof FirstDecay.proof

theorem GainOneLength.proof : GainOneLength.Stmt :=
  GainOneLength_of ChainExistence.proof LevelEnvironment.proof EllipsoidDecay.proof
    GridHitting.proof FirstSizeVariance.proof ComparisonLevel.proof ComparisonRatios.proof
    LowerLevelFields.proof LowerLevelMeans.proof SampleComponents.proof

theorem GainThree.proof : GainThree.Stmt :=
  GainThree.proof_of GainOneLength.proof LimitVoltage.proof

theorem LongWaves.proof : LongWaves.Stmt :=
  LongWaves_of LevelEnvironment.proof EllipsoidDecay.proof UnitTestVariance.proof
    LowerLevelFields.proof LowerLevelMeans.proof SampleComponents.proof

theorem CompactThree.proof : CompactThree.Stmt :=
  CompactThree_of StartCompact.proof GainThree.proof CompactDescent.proof

end HDHC
