module

public import HDHC.Defs.Network.Price

/-!
# Special values of the price
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Values of the price: at `h = Λ f` and `h = - Λᵀ f`, the minimum over the currents, pure
currents, a constant added to the voltage, the transposed network, and a scaled network. -/
def PriceValues.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Λ : Matrix X X ℝ), IsNetwork Λ → IsIrreducible Λ →
    (∀ f : X → ℝ, price Λ f (Λ *ᵥ f) = 2 * energy Λ f ∧
      price Λ f (-(Λᵀ *ᵥ f)) = 2 * energy Λ f ∧
      IsLeast {r : ℝ | ∃ h : X → ℝ, IsZeroTotal h ∧ r = price Λ f h} (energy Λ f)) ∧
    ∀ f h : X → ℝ, IsZeroTotal h →
      price Λ 0 h = dualEnergy Λ h ∧
      (∀ c : ℝ, price Λ (fun x => f x + c) h = price Λ f h) ∧
      price Λᵀ f h = price Λ f (-h) ∧
      ∀ s : ℝ, 0 < s → price (s • Λ) f (s • h) = s * price Λ f h

end HDHC
