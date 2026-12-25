module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The conditions (4.5) are closed
-/

@[expose] public section

namespace HDHC

/-- At fixed levels and constants, the families `(P, Mm, T, (T_i))` of matrices such that `T`,
`T_i` are networks with all conditions (4.5a), (4.5b) form a closed set. -/
def NodeSystemClosed.Stmt : Prop :=
  ∀ (d n b N : ℕ) (ι : Type) (C₀ B ρ l : ℝ) (li : ι → ℝ),
    IsClosed {q : (CellMap d n × Matrix (InnerNode d b N) (Terminal d n) ℝ) ×
      (RefinedMap d n b N × (ι → RefinedMap d n b N)) | IsNetwork q.2.1 ∧
        (∀ i, IsNetwork (q.2.2 i)) ∧ IsNodeSystem C₀ B ρ l li q.1.1 q.1.2 q.2.1 q.2.2}

end HDHC
