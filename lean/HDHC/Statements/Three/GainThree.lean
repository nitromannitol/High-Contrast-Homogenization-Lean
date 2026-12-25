module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.Three.Basic

/-!
# The gain in three dimensions
-/

@[expose] public section

namespace HDHC

/-- AC20e: for `d = 3`, `e = 1/2` and every `β ∈ (1/2, 4]` the closed proposition gives `GAIN(β,
m₀, 1/2; η, κ/10)` for `0 < η ≤ κ / (10⁵ (h + 10))`, `h = m₀ + 4`. This is the hypothesis of
`CompactDescent`. -/
def GainThree.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β η : ℝ) (m₀ : ℕ), 2000 ≤ 𝔟.compare →
    IsThreshold 3 𝔟 E₀ → IsShape β (1 / 2) → 2 ≤ m₀ → CompactBound 3 𝔟 E₀ β (1 / 2) m₀ →
    0 < η → η ≤ threeEta β m₀ → HasGain 3 𝔟 E₀ β (1 / 2) m₀ η (threeKappa β / 10)

end HDHC
