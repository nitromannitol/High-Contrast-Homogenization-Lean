module

public import HDHC.Defs.Compact.Minimum

/-!
# The closed proposition in three dimensions
-/

@[expose] public section

namespace HDHC

/-- AC15c: for `d = 3` and every `β₀ ∈ (1/2, 4]` there is an order `m₀`, depending on `β₀` only,
with the closed proposition for the shape exponent `e = 1/2`. -/
def CompactThree.Stmt : Prop :=
  ∀ β₀ : ℝ, 1 / 2 < β₀ → β₀ ≤ 4 → ∃ m₀ : ℕ, 2 ≤ m₀ ∧
    ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 2000 ≤ 𝔟.compare → IsThreshold 3 𝔟 E₀ →
      CompactBound 3 𝔟 E₀ β₀ (1 / 2) m₀

end HDHC
