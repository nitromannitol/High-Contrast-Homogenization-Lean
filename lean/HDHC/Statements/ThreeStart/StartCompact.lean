module

public import HDHC.Defs.Compact.Minimum

/-!
# The start of the induction, d = 3
-/

@[expose] public section

namespace HDHC

/-- T3.4: the closed proposition `𝒞(4, 2)` for `d = 3`, with the shape exponent `e = 1/2`. There is
no hypothesis on lower levels. -/
def StartCompact.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), IsThreshold 3 𝔟 E₀ → CompactBound 3 𝔟 E₀ 4 (1 / 2) 2

end HDHC
