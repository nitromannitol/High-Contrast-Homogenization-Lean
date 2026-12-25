module

public import HDHC.Defs.Compact.Minimum

/-!
# The start for d ≥ 4

Node C13b, instance `s = 13/8`, `b₀ = 1/2`. -/

@[expose] public section


namespace HDHC

/-- C13b for `d ≥ 4`: the closed proposition for `β = 3`, `m₀ = 2`, `e = 1/4`. -/
def CompactStartFour.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 4 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ →
    CompactBound d 𝔟 E₀ 3 (1 / 4) 2

end HDHC
