module

public import HDHC.Proofs.Cell.CellContacts
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.CellFour.ComparisonPrices
public import HDHC.Proofs.CellFour.LevelsBelow
public import HDHC.Proofs.Compact.CellSamples
public import HDHC.Proofs.Compact.CellSumVariance
public import HDHC.Proofs.Compact.ChainExistence
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.FieldBounds
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.FirstAverages
public import HDHC.Proofs.Compact.FirstDecay
public import HDHC.Proofs.Compact.FlatFour
public import HDHC.Proofs.Compact.FlatPriceMoments
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Compact.LowerLevelLoads
public import HDHC.Proofs.Compact.MassLevel
public import HDHC.Proofs.Compact.PreliminaryMoments
public import HDHC.Proofs.Compact.RandomLoads
public import HDHC.Proofs.Compact.ShapeAxioms
public import HDHC.Proofs.Compact.TailFour
public import HDHC.Proofs.Cube.Contrast
public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.Foundation.Closing
public import HDHC.Proofs.Foundation.ContrastMinimizers
public import HDHC.Proofs.Foundation.ContrastOrder
public import HDHC.Proofs.Foundation.ContrastSelfDual
public import HDHC.Proofs.Foundation.ReferenceContrastGeOne
public import HDHC.Proofs.Foundation.RescaledLaw
public import HDHC.Proofs.Network.Closing
public import HDHC.Proofs.Network.PriceDefect
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Proofs.Three.ComparisonLevel
public import HDHC.Proofs.Three.ComparisonRatios
public import HDHC.Proofs.Three.DeterminantRatio
public import HDHC.Proofs.ThreeStart.IsotropicSamples
public import HDHC.Proofs.ThreeStart.LinearVariance
public import HDHC.Proofs.ThreeStart.Voltage
public import HDHC.Proofs.Walk.AssemblyIteration
public import HDHC.Proofs.Walk.AssemblyLimit
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.FluxVariance
public import HDHC.Proofs.Walk.IterationChoice
public import HDHC.Proofs.Walk.IterationLimit
public import HDHC.Proofs.Walk.IterationNumbers
public import HDHC.Proofs.Walk.MassVariance

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem ComparisonPrices.proof : ComparisonPrices.Stmt :=
  ComparisonPrices_of PriceDuality.proof PriceValues.proof PriceDefect.proof

theorem LevelsBelow.proof : LevelsBelow.Stmt :=
  LevelsBelow_of LevelNetworks.proof

theorem CellSumVariance.proof : CellSumVariance.Stmt :=
  CellSumVariance.proof_of FluxVariance.proof

theorem FirstAverages.proof : FirstAverages.Stmt :=
  FirstAverages.proof_of FluxVariance.proof CellSamples.proof

theorem SurfaceToContrast.proof : SurfaceToContrast.Stmt :=
  SurfaceToContrast_of RobinNetwork.proof CellContacts.proof CubeWellPosed.proof
    ContrastOrder.proof ContrastSelfDual.proof ContrastMinimizers.proof
    ReferenceContrastGeOne.proof FiniteResponse.proof RescaledLaw.proof MeshLimitMean.proof

theorem LinearVariance.proof : LinearVariance.Stmt :=
  LinearVariance.proof_of FluxVariance.proof

theorem IterationDecay.proof : IterationDecay.Stmt :=
  iterationDecay_of IterationNumbers.proof EnergyIdentity.proof SplitAverage.proof
    AffineEnvironment.proof

theorem IterationChoice.proof : IterationChoice.Stmt :=
  IterationChoice.proof_of MassVariance.proof

theorem LimitVoltage.proof : LimitVoltage.Stmt :=
  limitVoltage_of IterationLimit.proof IterationChoice.proof

theorem ChainExistence.proof : ChainExistence.Stmt :=
  ChainExistence.proof_of LimitVoltage.proof

theorem FirstDecay.proof : FirstDecay.Stmt :=
  firstDecay_of LimitVoltage.proof EnvironmentTranspose.proof

theorem LevelDecay.proof : LevelDecay.Stmt :=
  levelDecay_of LevelEnvironment.proof FirstDecay.proof

theorem ShapeAxioms.proof : ShapeAxioms.Stmt :=
  ShapeAxioms.proof_of LimitVoltage.proof

theorem TailFour.proof : TailFour.Stmt :=
  TailFour.proof_of FluxVariance.proof CellSamples.proof FieldBounds.proof LevelDecay.proof

theorem ComparisonLevel.proof : ComparisonLevel.Stmt :=
  ComparisonLevel.proof_of LimitVoltage.proof

theorem ComparisonRatios.proof : ComparisonRatios.Stmt :=
  ComparisonRatios.proof_of LimitVoltage.proof

theorem DeterminantRatio.proof : DeterminantRatio.Stmt :=
  DeterminantRatio.proof_of LimitVoltage.proof

theorem StartVoltage.proof : StartVoltage.Stmt :=
  startVoltage_of LimitVoltage.proof

theorem StartSolutions.proof : StartSolutions.Stmt :=
  startSolutions_of LimitVoltage.proof EnvironmentTranspose.proof

theorem FlatFour.proof : FlatFour.Stmt :=
  FlatFour.proof_of FluxVariance.proof CellSamples.proof LevelDecay.proof KernelDerivative.proof
    FieldRegularity.proof

theorem FlatPriceMoments.proof : FlatPriceMoments.Stmt :=
  FlatPriceMoments.proof_of LevelEnvironment.proof StartSolutions.proof

theorem LowerLevelLoads.proof : LowerLevelLoads.Stmt :=
  LowerLevelLoads.proof_of LocalMinimizer.proof LevelEnvironment.proof StartSolutions.proof

theorem PreliminaryMoments.proof : PreliminaryMoments.Stmt :=
  PreliminaryMoments.proof_of LowerLevelLoads.proof LevelEnvironment.proof StartSolutions.proof

theorem RandomLoads.proof : RandomLoads.Stmt :=
  RandomLoads.proof_of LowerLevelLoads.proof StartSolutions.proof

theorem IsotropicSamples.proof : IsotropicSamples.Stmt :=
  IsotropicSamples.proof_of StartVoltage.proof LinearVariance.proof

end HDHC
