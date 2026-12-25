module

public import HDHC.Proofs.Closing.Cells
public import HDHC.Proofs.Closing.Large
public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Closing.Oscillation
public import HDHC.Proofs.Closing.Pairs
public import HDHC.Proofs.Closing.Phase
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Cube.Contrast
public import HDHC.Proofs.Cube.CubeMeasurable
public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.Exterior.BlockCount
public import HDHC.Proofs.Exterior.BlockProjection
public import HDHC.Proofs.Exterior.BlockRedraw
public import HDHC.Proofs.Exterior.CutExists
public import HDHC.Proofs.Exterior.CutRegularity
public import HDHC.Proofs.Exterior.DatumObservation
public import HDHC.Proofs.Exterior.LastTime
public import HDHC.Proofs.Exterior.ObservedVariance
public import HDHC.Proofs.Exterior.OneLevelCube
public import HDHC.Proofs.Exterior.PathRecord
public import HDHC.Proofs.Exterior.SlabChange
public import HDHC.Proofs.Exterior.SlabCosts
public import HDHC.Proofs.Exterior.SlabLaw
public import HDHC.Proofs.Exterior.SurfaceLevels
public import HDHC.Proofs.Exterior.ThinCrude
public import HDHC.Proofs.Exterior.ThinLevels
public import HDHC.Proofs.Exterior.ThinProposition
public import HDHC.Proofs.Foundation.Closing

/-!
# The upper bound for `d ≥ 4`

In dimension four the bound (9.3) for the thin levels is Proposition 9.1, whose hypotheses, the
statements of Sections 10 and 11, are proved here in full. Proposition 2.3, the bound on `Θ_L` and
the theorem follow.
-/

public section

namespace HDHC

/-- Proposition 9.1. -/
theorem ThinVariance.proof : ThinVariance.Stmt :=
  thinVariance_of ThinCrude.proof BlockProjection.proof BlockRedraw.proof BlockCount.proof
    CutExists.proof SlabLaw.proof CutRegularity.proof DatumObservation.proof GoodPhase.proof
    PathRecord.proof SlabChange.proof SlabCosts.proof

/-- Proposition 2.3 for `d ≥ 4`. -/
theorem SurfaceEstimateHigh.proof : SurfaceEstimateHigh.Stmt :=
  surfaceEstimateHigh_of_thin CubeMeasurable.proof CubeWellPosed.proof StartSolutions.proof
    LevelEnvironment.proof ShapeAxioms.proof CompactFour.proof TailFour.proof OneLevelCube.proof
    LargeLevels.proof SurfaceLevels.proof ChainExistence.proof VolumeBoundHigh.proof
    SurfaceLevelsFour.proof VolumeBoundFour.proof PairEnvironment.proof EarlierDecay.proof
    LastTime.proof ObservedVariance.proof LowerLevelMeans.proof ThinVariance.proof

/-- The bound of Theorem `r:1.1` on `Θ_L`. -/
theorem ContrastBoundHigh.proof : ContrastBoundHigh.Stmt :=
  ContrastBoundHigh_of SurfaceToContrast.proof SurfaceEstimateHigh.proof

/-- Theorem `r:1.1`. -/
theorem UpperBoundHigh.proof : UpperBoundHigh.Stmt :=
  UpperBoundHigh.proof_of ContrastBoundHigh.proof

end HDHC
