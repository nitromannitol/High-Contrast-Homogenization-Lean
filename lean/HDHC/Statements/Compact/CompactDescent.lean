module

public import HDHC.Defs.Compact.Fields

/-!
# The induction from the start and the step -/

@[expose] public section


namespace HDHC

/-- C23 for every `d ≥ 3`, with the gain as a hypothesis. The closed proposition holds at the start
`B`, and at every `β` in `(β₀, B]` the closed proposition of order `m` gives a gain that allows
steps of size `D m`. After `k` steps the order is `m₀ + k (d + 3)`; if the sum of the steps is at
least `B - β₀`, the closed proposition holds at `β₀`. The step may depend on the order, because for
`d = 3` the gain has `η = κ / (10⁵ (h + 10))`. -/
def CompactDescent.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β₀ B e : ℝ) (m₀ k : ℕ) (D : ℕ → ℝ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β₀ e → IsShape B e → β₀ ≤ B →
    2 ≤ m₀ → (∀ m, 0 < D m) →
    (∀ (β : ℝ) (m : ℕ), β₀ < β → β ≤ B → 2 ≤ m → CompactBound d 𝔟 E₀ β e m →
      ∃ η g : ℝ, 0 < η ∧ η < 1 ∧ 6 * D m < (2 * β - 1) * η ∧ β * η ≤ β - 1 / 2 ∧ η < 2 * g ∧
        HasGain d 𝔟 E₀ β e m η g) →
    B - β₀ ≤ ∑ j ∈ Finset.range k, D (m₀ + j * (d + 3)) →
    CompactBound d 𝔟 E₀ B e m₀ → CompactBound d 𝔟 E₀ β₀ e (m₀ + k * (d + 3))

end HDHC
