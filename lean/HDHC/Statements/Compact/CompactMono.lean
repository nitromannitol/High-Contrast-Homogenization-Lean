module

public import HDHC.Defs.Compact.Minimum

/-!
# Monotonicity of the closed proposition
-/

@[expose] public section


namespace HDHC

/-- C1c.2: the closed proposition is preserved when `β`, the derivative order or `e` increases. -/
def CompactMono.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β β' e e' : ℝ) (m₀ m₀' : ℕ),
    3 ≤ d → IsThreshold d 𝔟 E₀ → IsShape β e → IsShape β' e' → β ≤ β' → e ≤ e' → m₀ ≤ m₀' →
    CompactBound d 𝔟 E₀ β e m₀ → CompactBound d 𝔟 E₀ β' e' m₀'

end HDHC
