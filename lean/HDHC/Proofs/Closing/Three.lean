module

public import HDHC.Proofs.Closing.Bands
public import HDHC.Proofs.Closing.Gain
public import HDHC.Proofs.Closing.Start
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.LocalPrices
public import HDHC.Proofs.Cube.Contrast
public import HDHC.Proofs.Cube.CubeMeasurable
public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.Exterior.BandTail
public import HDHC.Proofs.Exterior.OneLevelCube
public import HDHC.Proofs.Exterior.RampExistence
public import HDHC.Proofs.Exterior.ReturnedMean
public import HDHC.Proofs.Exterior.StripFlat
public import HDHC.Proofs.Exterior.SurfaceLevels
public import HDHC.Proofs.Exterior.TrialDifference
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Foundation.Closing
public import HDHC.Proofs.Three.Surface
public import HDHC.Proofs.Three.SurfaceLarge
public import HDHC.Proofs.Three.WideStripLocal
public import HDHC.Proofs.Three.WideStripSlope
public import HDHC.Proofs.Walk.Closing

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem LargeLevelsThree.proof : LargeLevelsThree.Stmt :=
  LargeLevelsThree_of ChainExistence.proof LevelEnvironment.proof StartSolutions.proof
    MeanPrice.proof CubeIdentity.proof MeanComparison.proof LocalPrices.proof StartTail.proof
    RampExistence.proof TrialDifference.proof TrialMeasurable.proof WideStripLocal.proof
    WideStripSlope.proof StripFlat.proof ReturnedMean.proof WideBandPrice.proof BandTail.proof

theorem SurfaceEstimateThree.proof : SurfaceEstimateThree.Stmt :=
  SurfaceEstimateThree_of CubeMeasurable.proof CubeWellPosed.proof StartSolutions.proof
    LevelEnvironment.proof ShapeAxioms.proof CompactThree.proof StartTail.proof OneLevelCube.proof
    SurfaceLevels.proof ChainExistence.proof LargeLevelsThree.proof

theorem ContrastBoundThree.proof : ContrastBoundThree.Stmt :=
  ContrastBoundThree_of SurfaceToContrast.proof SurfaceEstimateThree.proof

theorem UpperBoundThree.proof : UpperBoundThree.Stmt :=
  UpperBoundThree.proof_of ContrastBoundThree.proof

end HDHC
