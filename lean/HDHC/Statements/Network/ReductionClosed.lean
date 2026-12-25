module

public import HDHC.Defs.Network.Class

/-!
# The conditions of the class are closed

Input of the measurable form of P4.1(iii).
-/

@[expose] public section

namespace HDHC

/-- At fixed parameters, the maps with (10)-(12) form a closed set, and so do the pairs `(P, T)`
with the comparison (14). -/
def ReductionClosed.Stmt : Prop :=
  ∀ (d n : ℕ) (l B t : ℝ),
    IsClosed {P : CellMap d n | IsTestRegular l B P} ∧
    IsClosed {q : CellMap d n × CellMap d n | ∀ z f : Terminal d n → ℝ,
      0 ≤ 32 * energy q.1 z + energy q.2 f + pairing q.2 z f + t * pairing q.1 f z}

end HDHC
