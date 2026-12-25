module

public import HDHC.Proofs.Walk.AdjointObservation
public import HDHC.Proofs.Walk.AdjointSolution
public import HDHC.Proofs.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.AffineResolvent
public import HDHC.Proofs.Walk.AreaOscillation
public import HDHC.Proofs.Walk.CellEnergyBound
public import HDHC.Proofs.Walk.ChangeEstimate
public import HDHC.Proofs.Walk.ChangeEstimateDatum
public import HDHC.Proofs.Walk.CorrectionPrice
public import HDHC.Proofs.Walk.CubeIdentity
public import HDHC.Proofs.Walk.Displacement
public import HDHC.Proofs.Walk.EnergyIdentity
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.HittingBound
public import HDHC.Proofs.Walk.InterpolationBounds
public import HDHC.Proofs.Walk.MassOscillation
public import HDHC.Proofs.Walk.MeanComparison
public import HDHC.Proofs.Walk.MeanPrice
public import HDHC.Proofs.Walk.ObservationDifference
public import HDHC.Proofs.Walk.PairMass
public import HDHC.Proofs.Walk.PairMassCube
public import HDHC.Proofs.Walk.PlateVoltage
public import HDHC.Proofs.Walk.SplitAverage
public import HDHC.Proofs.Walk.StationaryCancellation
public import HDHC.Proofs.Walk.StationaryParts
public import HDHC.Proofs.Walk.TransferBounds
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Proofs.Walk.VisitedCells
public import HDHC.Proofs.Walk.VisitedCellsMoments
public import HDHC.Proofs.Walk.WalkInvariance
public import HDHC.Proofs.Walk.WalkMark
public import HDHC.Proofs.Walk.WalkMeasurable
public import HDHC.Proofs.Walk.WalkRange
public import HDHC.Proofs.Walk.WalkResolvent
public import HDHC.Proofs.Walk.WalkVariance

/-!
# The walk: statements whose hypotheses are proved
-/

@[expose] public section

namespace HDHC

theorem VisitedCells.proof : VisitedCells.Stmt :=
  VisitedCells.proof_of HittingBound.proof WalkInvariance.proof

theorem VisitedCellsMoments.proof : VisitedCellsMoments.Stmt :=
  VisitedCellsMoments.proof_of HittingBound.proof WalkInvariance.proof

theorem WalkRange.proof : WalkRange.Stmt :=
  WalkRange.proof_of HittingBound.proof WalkInvariance.proof

theorem AdjointSolution.proof : AdjointSolution.Stmt :=
  AdjointSolution.proof_of WalkResolvent.proof WalkInvariance.proof

theorem CorrectionPrice.proof : CorrectionPrice.Stmt :=
  CorrectionPrice.proof_of WalkResolvent.proof WalkInvariance.proof GlobalNetwork.proof

theorem WalkMark.proof : WalkMark.Stmt :=
  WalkMark.proof_of WalkResolvent.proof WalkInvariance.proof

theorem CellEnergyBound.proof : CellEnergyBound.Stmt :=
  CellEnergyBound.proof_of GlobalNetwork.proof PlateVoltage.proof

theorem PairMass.proof : PairMass.Stmt :=
  PairMass.proof_of GlobalNetwork.proof PlateVoltage.proof

theorem MassOscillation.proof : MassOscillation.Stmt :=
  MassOscillation.proof_of GlobalNetwork.proof PlateVoltage.proof

theorem PairMassCube.proof : PairMassCube.Stmt :=
  PairMassCube.proof_of GlobalNetwork.proof PlateVoltage.proof

theorem StationaryParts.proof : StationaryParts.Stmt :=
  StationaryParts.proof_of GlobalNetwork.proof

theorem AffineResolvent.proof : AffineResolvent.Stmt :=
  AffineResolvent.proof_of WalkRange.proof WalkResolvent.proof CellEnergyBound.proof
    GlobalNetwork.proof PlateVoltage.proof

theorem AffineEnvironment.proof : AffineEnvironment.Stmt :=
  AffineEnvironment.proof_of WalkRange.proof WalkResolvent.proof CellEnergyBound.proof
    GlobalNetwork.proof PlateVoltage.proof WalkMeasurable.proof

theorem EnergyIdentity.proof : EnergyIdentity.Stmt :=
  EnergyIdentity.proof_of WalkRange.proof WalkResolvent.proof CellEnergyBound.proof
    GlobalNetwork.proof PlateVoltage.proof WalkMeasurable.proof

theorem SplitAverage.proof : SplitAverage.Stmt :=
  SplitAverage.proof_of WalkRange.proof WalkResolvent.proof CellEnergyBound.proof
    GlobalNetwork.proof PlateVoltage.proof WalkMeasurable.proof

theorem Displacement.proof : Displacement.Stmt :=
  Displacement.proof_of WalkRange.proof WalkResolvent.proof CellEnergyBound.proof
    GlobalNetwork.proof PlateVoltage.proof WalkMeasurable.proof WalkVariance.proof
    WalkInvariance.proof

theorem AdjointObservation.proof : AdjointObservation.Stmt :=
  AdjointObservation.proof_of WalkResolvent.proof WalkInvariance.proof GlobalNetwork.proof
    AffineResolvent.proof

theorem InterpolationBounds.proof : InterpolationBounds.Stmt :=
  InterpolationBounds.proof_of AreaOscillation.proof

theorem TransferBounds.proof : TransferBounds.Stmt :=
  TransferBounds.proof_of AreaOscillation.proof

theorem ObservationDifference.proof : ObservationDifference.Stmt :=
  ObservationDifference.proof_of GlobalNetwork.proof AdjointSolution.proof
    AdjointObservation.proof AffineResolvent.proof

theorem ChangeEstimate.proof : ChangeEstimate.Stmt :=
  ChangeEstimate.proof_of GlobalNetwork.proof AdjointSolution.proof AdjointObservation.proof
    AffineResolvent.proof AreaOscillation.proof

theorem ChangeEstimateDatum.proof : ChangeEstimateDatum.Stmt :=
  ChangeEstimateDatum.proof_of GlobalNetwork.proof AdjointSolution.proof AdjointObservation.proof
    AreaOscillation.proof

theorem StationaryCancellation.proof : StationaryCancellation.Stmt :=
  StationaryCancellation.proof_of StationaryParts.proof

theorem MeanPrice.proof : MeanPrice.Stmt :=
  MeanPrice.proof_of StationaryParts.proof

theorem MeanComparison.proof : MeanComparison.Stmt :=
  MeanComparison.proof_of StationaryParts.proof UnitPriceBounds.proof

theorem CubeIdentity.proof : CubeIdentity.Stmt :=
  CubeIdentity.proof_of StationaryParts.proof

end HDHC
