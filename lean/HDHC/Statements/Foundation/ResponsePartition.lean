module

public import HDHC.Defs.Foundation

/-!
# Subadditivity of `A(Q)`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- If finitely many open cubes `R i` in `Q` are disjoint and cover `Q` up to a null set, then
`A(Q)` is at most the average of the `A(R i)`, weighted by volume. -/
def ResponsePartition.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffSpace d) (Q : Cube d), 0 < Q.side →
    ∀ (ι : Type) [Fintype ι] (R : ι → Cube d), (∀ i, 0 < (R i).side) →
      (∀ i, (R i).toSet ⊆ Q.toSet) → Pairwise (fun i j => Disjoint (R i).toSet (R j).toSet) →
      volume (Q.toSet \ ⋃ i, (R i).toSet) = 0 →
      ∀ b : BlockVec d, responseForm Q.toSet a.field b ≤
        ∑ i, ((R i).side / Q.side) ^ d * responseForm (R i).toSet a.field b

end HDHC
