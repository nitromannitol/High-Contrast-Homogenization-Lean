module

public import HDHC.Defs.Network.Price

/-!
# The price is dual to itself
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (2.4): the price of a pair is the maximum of `𝒥(X, Y)²` over the pairs `Y` of price at most one,
and the half sum of two dual energies. In particular `𝒥(X, Y)² ≤ 𝒬(X) 𝒬(Y)`. -/
def PriceDuality.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Λ : Matrix X X ℝ), IsNetwork Λ → IsIrreducible Λ →
    ∀ f h : X → ℝ, IsZeroTotal h →
      0 ≤ price Λ f h ∧
      IsGreatest {r : ℝ | ∃ v k : X → ℝ, IsZeroTotal k ∧ price Λ v k ≤ 1 ∧
        r = pairPairing f h v k ^ 2} (price Λ f h) ∧
      price Λ f h = (dualEnergy Λ (h - Λ *ᵥ f) + dualEnergy Λ (h + Λᵀ *ᵥ f)) / 2 ∧
      ∀ v k : X → ℝ, IsZeroTotal k →
        pairPairing f h v k ^ 2 ≤ price Λ f h * price Λ v k

end HDHC
