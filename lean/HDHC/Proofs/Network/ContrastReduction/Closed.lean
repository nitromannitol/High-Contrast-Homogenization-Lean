module

public import HDHC.Statements.Network.ContrastReduction
import HDHC.Proofs.Network.ContrastReduction
import HDHC.Proofs.Network.NoObstruction
import HDHC.Proofs.Network.NetworkSeparation
import HDHC.Proofs.Network.NetworkCompactness
import HDHC.Proofs.Network.CyclicPotential
import HDHC.Proofs.Network.PerturbedMinimizer
import HDHC.Proofs.Network.ReductionTestsSuffice
import HDHC.Proofs.Network.ReductionTestsBound
import HDHC.Proofs.Network.ReductionTestsCombine

/-!
# Proof of `ContrastReduction.Stmt`

Target: `ContrastReduction.Stmt`, Proposition 4.1(iii). The assemblies are applied to the proofs of
the lemmas; no hypothesis is left.
-/

public section

namespace HDHC

theorem ContrastReduction.proof : ContrastReduction.Stmt :=
  ContrastReduction_of NetworkSeparation.proof NetworkCompactness.proof
    ReductionTestsSuffice.proof ReductionTestsBound.proof ReductionTestsCombine.proof
    (ReductionNoObstruction_of CyclicPotential.proof PerturbedMinimizer.proof)

end HDHC
