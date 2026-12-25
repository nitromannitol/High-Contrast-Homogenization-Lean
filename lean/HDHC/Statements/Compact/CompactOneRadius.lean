module

public import HDHC.Defs.Compact.Minimum

/-!
# One radius exponent is enough
-/

@[expose] public section


namespace HDHC

/-- C1c.1: if for each `c` the inequality of D8 holds for one `E ≥ E₀(e, c)`, then the closed
proposition holds. -/
def CompactOneRadius.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → IsThreshold d 𝔟 E₀ → IsShape β e →
    (∀ c, 1 ≤ c → ∃ E, E₀ e c ≤ E ∧ CompactBoundAt d 𝔟 β e m₀ c E) →
    CompactBound d 𝔟 E₀ β e m₀

end HDHC
