module

public import HDHC.Defs.Cell.RefinedNodes
public import HDHC.Defs.Network.Facts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The terminals and nodes lie in the closed cell

Helper for `NodeCubes.Stmt`.
-/

public section

namespace HDHC

namespace NodeCubes

theorem innerPoint_mem {d b N : ℕ} (p : InnerNode d b N) : p.point ∈ closedCell d := by
  intro j
  simp only [InnerNode.point]
  have h1 : ((p.idx j : ℕ) : ℝ) + 1 ≤ 3 ^ (b * p.depth) := by exact_mod_cast (p.idx j).2
  have h0 : (0 : ℝ) ≤ (p.idx j : ℕ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) < 3 ^ (b * p.depth) := by positivity
  have h4 : (((p.idx j : ℕ) : ℝ) + 1 / 2) * mesh (b * p.depth) ≤ 1 := by
    rw [mesh, ← div_eq_mul_inv, div_le_one h3]; linarith
  have h5 : 0 ≤ (((p.idx j : ℕ) : ℝ) + 1 / 2) * mesh (b * p.depth) := by
    unfold mesh; positivity
  rw [abs_le]; constructor <;> linarith

theorem vertexPoint_mem {d n b N : ℕ} (q : RefinedVertex d n b N) : q.point ∈ closedCell d := by
  rcases q with x | p
  · exact x.point_mem
  · exact innerPoint_mem p

end NodeCubes

end HDHC
