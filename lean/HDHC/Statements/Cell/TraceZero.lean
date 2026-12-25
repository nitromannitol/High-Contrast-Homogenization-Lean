module

public import HDHC.Defs.Cell.Boundary

/-!
# Zero trace and zero normal trace

Used without a statement. Ruling: It links the traces with the classes of (1.1).
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- `H¹₀(O)` is the set of `u ∈ H¹(O)` with trace zero, and the fields with zero divergence and zero
normal trace in the sense of (1.1) are those with the normal trace zero. -/
def TraceZero.Stmt : Prop :=
  ∀ (d : ℕ) (O : Box d), O.IsNondegenerate →
    (∀ u : H10Function O.toSet, IsTrace O u.toH1Function fun _ => 0) ∧
    (∀ u : H1Function O.toSet, (IsTrace O u fun _ => 0) →
      ∃ v : H10Function O.toSet, v.toH1Function = u) ∧
    ∀ j : Vec d → Vec d, IsSolenoidalZeroNormalTrace O.toSet j ↔ IsNormalTrace O j fun _ => 0

end HDHC
