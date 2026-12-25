module

public import HDHC.Defs.Network.Price

/-!
# The defect of a current is controlled by the price

Used.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- `⟨h - Λ f, z⟩² ≤ 2 𝒬(f, h) S(z)`. -/
def PriceDefect.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Λ : Matrix X X ℝ), IsNetwork Λ → IsIrreducible Λ →
    ∀ f h z : X → ℝ, IsZeroTotal h →
      ((h - Λ *ᵥ f) ⬝ᵥ z) ^ 2 ≤ 2 * price Λ f h * energy Λ z

end HDHC
