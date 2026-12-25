module

public import HDHC.Proofs.Closing.Gain
public import HDHC.Proofs.Three.WideBandPrice

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem WideBandPrice.proof : WideBandPrice.Stmt :=
  WideBandPrice.proof_of LongWaves.proof

end HDHC
