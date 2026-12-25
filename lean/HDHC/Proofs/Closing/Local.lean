module

public import HDHC.Proofs.Closing.Errors
public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Closing.Oscillation
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.AssemblyDescent
public import HDHC.Proofs.Compact.AssemblyLongGain
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.EllipsoidStartSet
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.LocalMeasurement
public import HDHC.Proofs.Compact.LongMeans
public import HDHC.Proofs.Compact.LowerLevelFields
public import HDHC.Proofs.Exterior.LastFields
public import HDHC.Proofs.Exterior.VolumeBoundFour
public import HDHC.Proofs.Exterior.VolumeBoundHigh
public import HDHC.Proofs.Three.EllipsoidExit
public import HDHC.Proofs.Three.TripExit
public import HDHC.Proofs.Walk.FluxVariance

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem LowerLevelFields.proof : LowerLevelFields.Stmt :=
  LowerLevelFields.proof_of LowerLevelLoads.proof EllipsoidStartSet.proof FluxVariance.proof
    LevelDecay.proof

theorem LastFields.proof : LastFields.Stmt :=
  LastFields.proof_of EarlierDecay.proof LowerLevelFields.proof

theorem VolumeBoundFour.proof : VolumeBoundFour.Stmt :=
  VolumeBoundFour.proof_of EarlierDecay.proof LowerLevelFields.proof

theorem VolumeBoundHigh.proof : VolumeBoundHigh.Stmt :=
  VolumeBoundHigh.proof_of EarlierDecay.proof LowerLevelFields.proof

theorem EllipsoidExit.proof : EllipsoidExit.Stmt :=
  EllipsoidExit.proof_of LocalMeasurement.proof

theorem TripExit.proof : TripExit.Stmt :=
  TripExit.proof_of EllipsoidExit.proof

theorem LongMeans.proof : LongMeans.Stmt :=
  LongMeans.proof_of LowerLevelMeans.proof LowerLevelFields.proof EarlierDecay.proof
    LevelDecay.proof

theorem LongGain.proof : LongGain.Stmt :=
  longGain_of LongMeans.proof KernelDerivative.proof FieldRegularity.proof

theorem CompactFour.proof : CompactFour.Stmt :=
  compactFour_of CompactMono.proof CompactStartFour.proof LongGain.proof CompactDescent.proof

end HDHC
