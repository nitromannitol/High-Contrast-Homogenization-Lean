module

public import HDHC.Defs.Network.Price

/-!
# The exchange of a pair
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Let `S s = h - 𝖪 f` and `f_± = (f ± s) / 2`. The pair `X = (f, h)` is the sum of
`X_+ = (f_+, Λ f_+)` and `X_- = (f_-, - Λᵀ f_-)`, and `X♯ = X_+ - X_-` satisfies
`𝒥(X, X♯) = 𝒬(X♯) = 𝒬(X) = 2 S(f_+) + 2 S(f_-)`. A solution `s` exists by `PriceAttained.Stmt`. -/
def PriceExchange.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Λ : Matrix X X ℝ), IsNetwork Λ → IsIrreducible Λ →
    ∀ f h s fp fm : X → ℝ, IsZeroTotal h → symPart Λ *ᵥ s = h - antiPart Λ *ᵥ f →
      fp = (1 / 2 : ℝ) • (f + s) → fm = (1 / 2 : ℝ) • (f - s) →
        f = fp + fm ∧ h = Λ *ᵥ fp - Λᵀ *ᵥ fm ∧
        IsZeroTotal (Λ *ᵥ fp + Λᵀ *ᵥ fm) ∧
        pairPairing f h (fp - fm) (Λ *ᵥ fp + Λᵀ *ᵥ fm) = price Λ f h ∧
        price Λ (fp - fm) (Λ *ᵥ fp + Λᵀ *ᵥ fm) = price Λ f h ∧
        price Λ f h = 2 * energy Λ fp + 2 * energy Λ fm

end HDHC
