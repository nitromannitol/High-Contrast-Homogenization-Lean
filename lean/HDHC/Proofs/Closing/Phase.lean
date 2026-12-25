module

public import HDHC.Proofs.Exterior.CutChange
public import HDHC.Proofs.Exterior.GoodPhase
public import HDHC.Proofs.Exterior.MaxWeightMoments
public import HDHC.Proofs.Exterior.SampleRegularity
public import HDHC.Proofs.Exterior.ThinScales
public import HDHC.Proofs.Exterior.TotalCosts

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem GoodPhase.proof : GoodPhase.Stmt :=
  goodPhase_of SampleRegularity.proof MaxWeightMoments.proof TotalCosts.proof ThinScales.proof
    CutChange.proof

end HDHC
