module

public import HDHC.Proofs.Cell.BoxPoincare
public import HDHC.Proofs.Cell.CellContacts
public import HDHC.Proofs.Cell.CutLimit
public import HDHC.Proofs.Cell.ForwardExtension
public import HDHC.Proofs.Cell.ForwardMeanMeasurable
public import HDHC.Proofs.Cell.MeshDomination
public import HDHC.Proofs.Cell.MeshLimit
public import HDHC.Proofs.Cell.MeshLimitMean
public import HDHC.Proofs.Cell.NonlinearTest
public import HDHC.Proofs.Cell.NormalTraceGreen
public import HDHC.Proofs.Cell.PairMeanBound
public import HDHC.Proofs.Cell.PatchBoxes
public import HDHC.Proofs.Cell.PatchPairing
public import HDHC.Proofs.Cell.PatchSum
public import HDHC.Proofs.Cell.PatchTests
public import HDHC.Proofs.Cell.RobinClass
public import HDHC.Proofs.Network.ClassCellBounds
public import HDHC.Statements.Cell.CheckClass
public import HDHC.Proofs.Cell.RobinEnergy
public import HDHC.Proofs.Cell.RobinMean
public import HDHC.Proofs.Cell.RobinMeasurable
public import HDHC.Proofs.Cell.RobinNetwork
public import HDHC.Proofs.Cell.TraceExists
public import HDHC.Proofs.Cell.TraceOperations
public import HDHC.Proofs.Cell.TraceSubBox
public import HDHC.Proofs.Cell.TraceUnique
public import HDHC.Proofs.Cell.TraceZero
public import HDHC.Proofs.Cube.CubeMeasurable
public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.Foundation.PairMatrixSwap
public import HDHC.Proofs.Network.PriceAttained
public import HDHC.Proofs.Network.PriceExchange
public import HDHC.Statements.Cell.Check

/-!
# Cells: statements whose hypotheses are proved
-/

@[expose] public section

namespace HDHC

theorem NormalTraceGreen.proof : NormalTraceGreen.Stmt :=
  NormalTraceGreen.proof_of TraceExists.proof

theorem TraceOperations.proof : TraceOperations.Stmt :=
  TraceOperations.proof_of TraceExists.proof

theorem ForwardExtension.proof : ForwardExtension.Stmt :=
  ForwardExtension.proof_of TraceExists.proof TraceUnique.proof TraceOperations.proof

theorem RobinNetwork.proof : RobinNetwork.Stmt :=
  RobinNetwork.proof_of ForwardExtension.proof TraceUnique.proof

theorem RobinEnergy.proof : RobinEnergy.Stmt :=
  RobinEnergy.proof_of ForwardExtension.proof

theorem RobinMeasurable.proof : RobinMeasurable.Stmt :=
  RobinMeasurable.proof_of CellContacts.proof TraceExists.proof TraceUnique.proof
    ForwardExtension.proof

theorem ForwardMeanMeasurable.proof : ForwardMeanMeasurable.Stmt :=
  ForwardMeanMeasurable.proof_of CellContacts.proof TraceExists.proof TraceUnique.proof
    ForwardExtension.proof

theorem BoxPoincare.proof : BoxPoincare.Stmt :=
  BoxPoincare.proof_of TraceExists.proof

theorem RobinMean.proof : RobinMean.Stmt :=
  RobinMean.proof_of TraceExists.proof RobinEnergy.proof TraceZero.proof CellContacts.proof

theorem CellPrice.proof : CellPrice.Stmt :=
  CellPrice_of RobinNetwork.proof RobinEnergy.proof NormalTraceGreen.proof PriceAttained.proof
    PriceExchange.proof PairMatrixSwap.proof

theorem MeshDomination.proof : MeshDomination.Stmt :=
  MeshDomination.proof_of CellPrice.proof CellContacts.proof

theorem MeshLimit.proof : MeshLimit.Stmt :=
  MeshLimit.proof_of CellPrice.proof CellContacts.proof

theorem MeshLimitMean.proof : MeshLimitMean.Stmt :=
  MeshLimitMean.proof_of CellPrice.proof CellContacts.proof RobinNetwork.proof RobinMeasurable.proof
    CubeWellPosed.proof CubeMeasurable.proof

theorem PatchPairing.proof : PatchPairing.Stmt :=
  PatchPairing.proof_of BoxPoincare.proof PairMeanBound.proof NormalTraceGreen.proof
    TraceOperations.proof TraceExists.proof TraceSubBox.proof CellContacts.proof

theorem PatchSum.proof : PatchSum.Stmt :=
  PatchSum.proof_of BoxPoincare.proof PairMeanBound.proof NormalTraceGreen.proof
    TraceOperations.proof TraceExists.proof TraceSubBox.proof CellContacts.proof
    RobinNetwork.proof RobinEnergy.proof

theorem CutLimit.proof : CutLimit.Stmt :=
  CutLimit.proof_of RobinNetwork.proof RobinEnergy.proof ForwardExtension.proof TraceExists.proof
    TraceOperations.proof TraceSubBox.proof CellContacts.proof NormalTraceGreen.proof

theorem PatchTests.proof : PatchTests.Stmt :=
  PatchTests.proof_of RobinMean.proof PatchBoxes.proof PatchSum.proof CutLimit.proof
    RobinNetwork.proof RobinEnergy.proof CellContacts.proof

theorem NonlinearTest.proof : NonlinearTest.Stmt :=
  NonlinearTest.proof_of PatchTests.proof RobinNetwork.proof CellContacts.proof

theorem RobinClass.proof : RobinClass.Stmt :=
  RobinClass.proof_of RobinMean.proof NonlinearTest.proof RobinNetwork.proof CellContacts.proof

theorem RobinCellBounds.proof : RobinCellBounds.Stmt :=
  RobinCellBounds_of RobinClass.proof ClassCellBounds.proof

end HDHC
