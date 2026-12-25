module

public import HDHC.Defs.Cell.RefinedNodes

/-!
# The nodes and the descendants of the cell
-/

@[expose] public section

namespace HDHC

/-- The cubes of the nodes of depth `j` are the descendants of the cell of side `h_j = 3^{-b j}`,
each once. The number of nodes of depth at most `k(l)` is at most `c l^c`. -/
def NodeCubes.Stmt : Prop :=
  ∀ d b : ℕ, (∀ (N : ℕ) (p : InnerNode d b N), IsTriadicDescendant (unitCell 0) p.cube) ∧
    (∀ (N j : ℕ) (D : Cube d), 1 ≤ j → j ≤ N → IsTriadicDescendant (unitCell 0) D →
      D.side = mesh (b * j) → ∃! p : InnerNode d b N, p.depth = j ∧ p.cube = D) ∧
    ∃ c : ℝ, ∀ l : ℝ, 1 ≤ l → (Fintype.card (InnerNode d b (nodeDepth l)) : ℝ) ≤ c * l ^ c

end HDHC
