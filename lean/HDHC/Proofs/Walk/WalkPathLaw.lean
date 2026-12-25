module

public import HDHC.Statements.Walk.WalkPathLaw
public import HDHC.Defs.Walk.SanityChain

/-!
# The weights on killed paths are probabilities: proof

Target `HDHC.WalkPathLaw.Stmt`. The content is proved in `HDHC/Defs/Walk/SanityChain.lean`.
-/

public section

namespace HDHC

theorem WalkPathLaw.proof : WalkPathLaw.Stmt := fun _ _ _ _ _ hW x =>
  ⟨KilledWalk.tsum_pathWeight hW x, fun q => KilledWalk.tsum_lifetimesWeight hW q x⟩

end HDHC
