module

public import HDHC.Defs.Compact.Minimum

/-!
# Proposition 7.1 for d ≥ 4
-/

@[expose] public section


namespace HDHC

/-- **Proposition 7.1**, C23b: for `d ≥ 4` and every `β₀ ∈ (1/2, 3]` there is an order `m₀`,
depending on `d` and `β₀` only, with the closed proposition for all `e ∈ [1/4, 1/2]`. -/
def CompactFour.Stmt : Prop :=
  ∀ (d : ℕ) (β₀ : ℝ), 4 ≤ d → 1 / 2 < β₀ → β₀ ≤ 3 → ∃ m₀ : ℕ, 2 ≤ m₀ ∧
    ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ →
      ∀ e : ℝ, 1 / 4 ≤ e → e ≤ 1 / 2 → CompactBound d 𝔟 E₀ β₀ e m₀

end HDHC
