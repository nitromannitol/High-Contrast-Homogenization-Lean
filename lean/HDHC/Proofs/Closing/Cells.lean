module

public import HDHC.Proofs.Cell.CellContacts
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.CellFour.CellNetworks
public import HDHC.Proofs.CellFour.CellTranslation
public import HDHC.Proofs.CellFour.Elimination
public import HDHC.Proofs.CellFour.InnerMeanBound
public import HDHC.Proofs.CellFour.InnerMeanMeasurable
public import HDHC.Proofs.CellFour.InteriorTest
public import HDHC.Proofs.CellFour.InteriorTestSmooth
public import HDHC.Proofs.CellFour.NoNodeObstruction
public import HDHC.Proofs.CellFour.NodeSystemClosed
public import HDHC.Proofs.CellFour.NodeSystemExists
public import HDHC.Proofs.CellFour.NodeTestsBound
public import HDHC.Proofs.CellFour.NodeTestsCombine
public import HDHC.Proofs.CellFour.RecoveredVoltages
public import HDHC.Proofs.CellFour.RefinedNetworks
public import HDHC.Proofs.CellFour.SystemClass
public import HDHC.Proofs.CellFour.SystemComparison
public import HDHC.Proofs.CellFour.SystemProducts
public import HDHC.Proofs.CellFour.TestMollification
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Exterior.SurfaceLevelsFour
public import HDHC.Proofs.Network.MeasurableSelection
public import HDHC.Proofs.Network.NetworkCompactness
public import HDHC.Proofs.Network.NetworkSeparation
public import HDHC.Proofs.Three.ConditionalCompletion
public import HDHC.Proofs.Three.FirstSize
public import HDHC.Proofs.Three.InteriorProjection
public import HDHC.Proofs.Three.LayerChange
public import HDHC.Proofs.Three.UnitTestSize

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem InteriorTest.proof : InteriorTest.Stmt :=
  InteriorTest_of InteriorTestSmooth.proof TestMollification.proof

theorem NoNodeObstruction.proof : NoNodeObstruction.Stmt :=
  NoNodeObstruction_of RecoveredVoltages.proof InteriorTest.proof InnerMeanBound.proof
    RobinClass.proof

theorem NodeSystemExists.proof : NodeSystemExists.Stmt :=
  NodeSystemExists_of NetworkSeparation.proof NetworkCompactness.proof NodeTestsBound.proof
    NodeTestsCombine.proof NoNodeObstruction.proof

theorem RefinedNetworks.proof : RefinedNetworks.Stmt :=
  RefinedNetworks_of NodeSystemExists.proof NodeSystemClosed.proof MeasurableSelection.proof
    SystemClass.proof SystemComparison.proof SystemProducts.proof ComparisonPrices.proof
    Elimination.proof RobinClass.proof RobinMeasurable.proof InnerMeanMeasurable.proof

theorem FirstSizeVariance.proof : FirstSizeVariance.Stmt :=
  FirstSizeVariance_of InteriorProjection.proof UnitTestSize.proof LayerChange.proof
    ConditionalCompletion.proof

theorem CellNetworks.proof : CellNetworks.Stmt :=
  CellNetworks_of RefinedNetworks.proof CellTranslation.proof CellContacts.proof RobinEnergy.proof

theorem SurfaceLevelsFour.proof : SurfaceLevelsFour.Stmt :=
  SurfaceLevelsFour.proof_of CellNetworks.proof InnerMeanMeasurable.proof

end HDHC
