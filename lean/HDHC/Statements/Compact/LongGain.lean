module

public import HDHC.Defs.Compact.Fields

/-!
# The gain for d ≥ 4
-/

@[expose] public section


namespace HDHC

/-- C19b, (8.10): for `d ≥ 4` and `β ≤ 3` the closed proposition gives the gain with `η = δ / 1000`,
`g = δ / 11`, where `δ = min(1/40, (2β - 1)/20)`. -/
def LongGain.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    4 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → β ≤ 3 → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ →
    let δ := min (1 / 40) ((2 * β - 1) / 20)
    HasGain d 𝔟 E₀ β e m₀ (δ / 1000) (δ / 11)

end HDHC
