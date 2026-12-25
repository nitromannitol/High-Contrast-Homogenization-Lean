module

public import HDHC.Proofs.CellFour.LevelOneCompanion
public import HDHC.Proofs.Exterior.PairEnvironment

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem PairEnvironment.proof : PairEnvironment.Stmt :=
  PairEnvironment.proof_of LevelOneCompanion.proof

end HDHC
