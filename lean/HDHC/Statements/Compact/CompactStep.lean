module

public import HDHC.Defs.Compact.Fields

/-!
# The step of the induction
-/

@[expose] public section


namespace HDHC

/-- C23a: the closed proposition for `β`, with the gain, gives it for `β - Δ` with `d + 3` more
derivatives. -/
def CompactStep.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e →
    2 ≤ m₀ → 0 < η → η < 1 → 0 < Δ →
    6 * Δ < (2 * β - 1) * η → β * η ≤ β - 1 / 2 → η < 2 * g →
    CompactBound d 𝔟 E₀ β e m₀ → HasGain d 𝔟 E₀ β e m₀ η g →
    CompactBound d 𝔟 E₀ (β - Δ) e (m₀ + d + 3)

end HDHC
