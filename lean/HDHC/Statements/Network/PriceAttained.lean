module

public import HDHC.Defs.Network.Price

/-!
# The dual energy is finite and attained
-/

@[expose] public section

open Matrix

namespace HDHC

/-- For an irreducible network and a current `k` of total zero, the supremum in `‖k‖²_{S⁻¹}` is a
maximum, attained at the solutions `s` of `S s = k`, which exist and are unique up to a constant.
The value is `S(s)`, and it is zero only for `k = 0`. -/
def PriceAttained.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Λ : Matrix X X ℝ), IsNetwork Λ → IsIrreducible Λ →
    ∀ k : X → ℝ, IsZeroTotal k →
      BddAbove (Set.range fun f : X → ℝ => 2 * (k ⬝ᵥ f) - energy Λ f) ∧
      (∃ s : X → ℝ, symPart Λ *ᵥ s = k) ∧
      (∀ s : X → ℝ, symPart Λ *ᵥ s = k → dualEnergy Λ k = energy Λ s ∧
        dualEnergy Λ k = k ⬝ᵥ s) ∧
      (∀ s s' : X → ℝ, symPart Λ *ᵥ s = k → symPart Λ *ᵥ s' = k → ∃ c : ℝ, ∀ x, s' x = s x + c) ∧
      (dualEnergy Λ k = 0 → k = 0)

end HDHC
