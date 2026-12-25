module

public import HDHC.Proofs.Exterior.LocalEnergy
import HDHC.Proofs.Exterior.LocalEnergyNodes
import HDHC.Proofs.Exterior.LocalEnergyRobin

/-!
# The local bound of the energy, without hypotheses

The two cases of the class are proved in files which use `LocalEnergy.lean` themselves, so the
theorem stands here.
-/

public section

namespace HDHC

/-- The local bound of the energy. -/
theorem LocalEnergy.proof : LocalEnergy.Stmt :=
  localEnergy_of LocalEnergyRobin.proof LocalEnergyNodes.proof

end HDHC
