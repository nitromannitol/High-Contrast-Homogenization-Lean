module

public import HDHC.Defs.Compact.Fields

/-!
# FLAT(3) in three dimensions

Node T3.3, corollary.
-/

@[expose] public section

namespace HDHC

/-- FLAT(3) for `d = 3`: the means of the two fields at the length `U³`, with the derivatives of
order at most five, are bounded up to a loss. A derivative of a mean is the mean with a derivative
of the kernel, a multiple of an element of `𝔎₂`. -/
def StartFlat.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (c : ℝ), 1 ≤ c → HasFlat 3 𝔟 3 c

end HDHC
