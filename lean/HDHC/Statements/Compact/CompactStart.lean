module

public import HDHC.Defs.Compact.Fields
public import HDHC.Statements.Compact.LevelDecay

/-!
# The starting case
-/

@[expose] public section


namespace HDHC

/-- C13b: `FLAT(s)` and DEC for every class constant give the closed proposition for `β ≥ s + 1/2 +
b₀`, `b₀ > 1/d`, `m₀ = 2`. -/
def CompactStart.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e s b₀ : ℝ), 3 ≤ d → IsThreshold d 𝔟 E₀ →
    IsShape β e → 1 / 2 ≤ s → 1 / (d : ℝ) < b₀ → s + 1 / 2 + b₀ ≤ β →
    (∀ c, 1 ≤ c → HasFlat d 𝔟 s c) →
    (∀ c, 1 ≤ c → ∃ a θ₀ : ℝ, 0 < a ∧ 0 ≤ θ₀ ∧ HasLevelDecay d 𝔟 c a θ₀) →
    CompactBound d 𝔟 E₀ β e 2

end HDHC
