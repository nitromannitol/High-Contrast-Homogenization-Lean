module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The conditions (4.5) give (4.4)

Proposition `c:p4.1i`, Step 1, *Products*.
-/

@[expose] public section

namespace HDHC

/-- (4.4) with the constant `8 B` for a solution of (4.5a), (4.5b). -/
def SystemProducts.Stmt : Prop :=
  ∀ (d n b N : ℕ), 1 ≤ d → ∀ (ι : Type) (C₀ B ρ l : ℝ) (li : ι → ℝ), 32 ≤ C₀ → 4 ≤ B → 1 ≤ l →
    l < ρ → (∀ i, 1 ≤ li i ∧ li i < l) →
      ∀ (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (T : RefinedMap d n b N)
        (Tc : ι → RefinedMap d n b N), IsNetwork P → IsNetwork T → (∀ i, IsNetwork (Tc i)) →
        IsNodeSystem C₀ B ρ l li P Mm T Tc →
          HasNodeBound N (8 * B) T ∧ ∀ i, HasNodeBound (nodeDepth (li i)) (8 * B) (Tc i)

end HDHC
