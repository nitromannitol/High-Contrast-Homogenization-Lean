module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Proofs.Exterior.OneLevelCube
public import HDHC.Proofs.ThreeStart.CubeMeans
public import HDHC.Proofs.ThreeStart.FieldMeans
public import HDHC.Proofs.ThreeStart.FluxResponse
public import HDHC.Proofs.ThreeStart.GoodCubes
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Proofs.ThreeStart.LongTail
public import HDHC.Proofs.ThreeStart.SeparateMoments
public import HDHC.Proofs.ThreeStart.StrictGain
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.LossMoments

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem OneLevelTrial.proof : OneLevelTrial.Stmt :=
  oneLevelTrial_of OneLevelCube.proof

theorem CubeMeanDecay.proof : CubeMeanDecay.Stmt :=
  cubeMeanDecay_of StartSolutions.proof OneLevelTrial.proof FieldMeans.proof

theorem GoodCubes.proof : GoodCubes.Stmt :=
  GoodCubes.proof_of CubeMeanDecay.proof StartSolutions.proof

theorem StrictGain.proof : StrictGain.Stmt :=
  StrictGain.proof_of LinearVariance.proof GoodCubes.proof FluxResponse.proof StartVoltage.proof
    StartSolutions.proof StationaryCancellation.proof MeanComparison.proof AffineResolvent.proof
    AffineEnvironment.proof LossMoments.proof GlobalNetwork.proof

theorem SeparateMoments.proof : SeparateMoments.Stmt :=
  SeparateMoments.proof_of StrictGain.proof StartVoltage.proof StartSolutions.proof

theorem LongTail.proof : LongTail.Stmt :=
  LongTail.proof_of SeparateMoments.proof

theorem CubeMeanOneLevel.proof : CubeMeanOneLevel.Stmt :=
  cubeMeanOneLevel_of StartSolutions.proof OneLevelTrial.proof LongTail.proof

theorem StartTail.proof : StartTail.Stmt :=
  startTail_of LevelEnvironment.proof LongTail.proof

end HDHC
