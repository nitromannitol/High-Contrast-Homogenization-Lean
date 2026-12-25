module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Three.GridHitting

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem GridHitting.proof : GridHitting.Stmt :=
  GridHitting.proof_of LowerLevelLoads.proof LevelDecay.proof

end HDHC
