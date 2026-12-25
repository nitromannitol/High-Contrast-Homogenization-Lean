module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.DifferenceCostLong
public import HDHC.Proofs.Compact.FieldBounds
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.PotentialPrice

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem DifferenceCostLong.proof : DifferenceCostLong.Stmt :=
  DifferenceCostLong.proof_of LevelDecay.proof FieldRegularity.proof FieldBounds.proof
    KernelDerivative.proof MeanPotential.proof

theorem PotentialPrice.proof : PotentialPrice.Stmt :=
  PotentialPrice.proof_of LevelDecay.proof

end HDHC
