module

public import HDHC.Defs.Compact.Fields

/-!
# TAIL(1/25) in three dimensions
-/

@[expose] public section

namespace HDHC

/-- TAIL(1/25) for `d = 3`, for kernels in `𝔎₂`. By `HasTail.mono` it holds for all kernels of
higher order. -/
def StartTail.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (c : ℝ), 1 ≤ c → HasTail 3 𝔟 1 (1 / 25) c

end HDHC
