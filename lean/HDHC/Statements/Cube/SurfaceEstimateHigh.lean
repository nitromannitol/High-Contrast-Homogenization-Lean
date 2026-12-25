module

public import HDHC.Defs.Cube.Surface

/-!
# Proposition 2.3
-/

@[expose] public section

namespace HDHC

/-- Proposition 2.3: the surface estimate for `d ≥ 4`, with the exponent one. -/
def SurfaceEstimateHigh.Stmt : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → SurfaceEstimate d γ 1

end HDHC
