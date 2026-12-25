module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.EarlierDecay
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.SmoothedGradient
public import HDHC.Proofs.Compact.SmoothedOscillation
public import HDHC.Proofs.Compact.StationaryOscillation
public import HDHC.Proofs.Walk.MassVariance

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem SmoothedGradient.proof : SmoothedGradient.Stmt :=
  SmoothedGradient.proof_of LowerLevelLoads.proof KernelDerivative.proof

theorem SmoothedOscillation.proof : SmoothedOscillation.Stmt :=
  SmoothedOscillation.proof_of LowerLevelLoads.proof KernelDerivative.proof ChainExistence.proof

theorem StationaryOscillation.proof : StationaryOscillation.Stmt :=
  StationaryOscillation.proof_of LowerLevelLoads.proof KernelDerivative.proof ChainExistence.proof

theorem EarlierDecay.proof : EarlierDecay.Stmt :=
  EarlierDecay.proof_of MassVariance.proof StationaryOscillation.proof

end HDHC
