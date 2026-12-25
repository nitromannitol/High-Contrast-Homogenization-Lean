module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The conditions (4.5) give the class
-/

@[expose] public section

namespace HDHC

/-- The maps obtained by elimination from a solution of (4.5a), (4.5b) are in the class with the
constant `B`. -/
def SystemClass.Stmt : Prop :=
  ∀ (d n b N : ℕ), 1 ≤ d → ∀ (ι : Type) (C₀ B ρ l : ℝ) (li : ι → ℝ), 32 ≤ C₀ → 4 ≤ B → 1 ≤ l →
    l < ρ → (∀ i, 1 ≤ li i ∧ li i < l) →
      ∀ (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (T : RefinedMap d n b N)
        (Tc : ι → RefinedMap d n b N), IsNetwork P → IsNetwork T → (∀ i, IsNetwork (Tc i)) →
        IsNodeSystem C₀ B ρ l li P Mm T Tc →
          (∀ Λ : CellMap d n, IsElimination T (l • Λ) → InClass l B Λ) ∧
          ∀ i, ∀ Λ : CellMap d n, IsElimination (Tc i) (li i • Λ) → InClass (li i) B Λ

end HDHC
