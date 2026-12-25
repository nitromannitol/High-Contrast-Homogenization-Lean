module

public import HDHC.Defs.Network.Class

/-!
# Products and commutators in the class
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (4.2): if `Λ` is in the class `𝓡(√U, B)`, then `Λ / √U` and its transpose are irreducible
networks with the four cell bounds, with constants `c` and `c B²`. The constant depends on `d`
only. -/
def ClassCellBounds.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U B : ℝ), 1 ≤ U → 1 ≤ B → ∀ Λ : CellMap d n, InClass (√U) B Λ →
      IsNetwork Λ ∧ IsIrreducible Λ ∧
      HasCellBounds U c (c * B ^ 2) ((√U)⁻¹ • Λ) ∧
      HasCellBounds U c (c * B ^ 2) ((√U)⁻¹ • Λᵀ)

end HDHC
