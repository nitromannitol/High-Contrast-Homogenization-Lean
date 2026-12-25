module

public import HDHC.Defs.Cube.Surface

/-!
# The surface estimate in three dimensions

Node P2.3 for `d = 3`.
-/

@[expose] public section

namespace HDHC

/-- The surface estimate for `d = 3` with the exponent `1 + ε`, for every `ε > 0`. The exponent `C₀`
of the constant depends on `ε` and `γ`. -/
def SurfaceEstimateThree.Stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → SurfaceEstimate 3 γ (1 + ε)

end HDHC
