module

public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Exterior.StripLocal

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem StripLocal.proof : StripLocal.Stmt :=
  StripLocal.proof_of LastFields.proof

end HDHC
