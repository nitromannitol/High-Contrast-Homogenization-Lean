module

public import HDHC.Statements.CellFour.NodeCubes
import HDHC.Proofs.Cell.PatchPairing.Geometry
import HDHC.Proofs.CellFour.NodeScalesExist

/-!
# Proof of `NodeCubes.Stmt`

Target: `NodeCubes.Stmt`. The cube of a node is the cube `C6.sub` of the cell with the same index.
-/

public section

namespace HDHC

namespace NodeCubes

private theorem cube_eq_sub {d b N : ℕ} (p : InnerNode d b N) :
    p.cube = C6.sub 0 (b * p.depth) p.idx := by
  refine Cube.ext (funext fun i => ?_) rfl
  simp [InnerNode.cube, InnerNode.point, C6.sub, C6.base]

private theorem exists_node {d b N j : ℕ} {D : Cube d} (hj : 1 ≤ j) (hjN : j ≤ N)
    (hD : IsTriadicDescendant (unitCell 0) D) (hs : D.side = mesh (b * j)) :
    ∃ p : InnerNode d b N, p.depth = j ∧ p.cube = D := by
  obtain ⟨l, m, rfl⟩ := C6.exists_eq_sub hD
  obtain rfl : l = b * j := C6.mesh_injective hs
  obtain ⟨g, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
  exact ⟨⟨⟨g, by omega⟩, m⟩, rfl, cube_eq_sub _⟩

private theorem node_eq {d b N : ℕ} {p q : InnerNode d b N} (h : p.depth = q.depth)
    (hc : p.cube = q.cube) : p = q := by
  obtain ⟨g, m⟩ := p
  obtain ⟨g', m'⟩ := q
  obtain rfl : g = g' := Fin.ext (Nat.succ.inj h)
  obtain rfl : m = m' := by
    funext i
    have h1 := congrFun (congrArg Cube.center hc) i
    simp only [InnerNode.cube, InnerNode.point, InnerNode.depth] at h1
    have h2 := mul_right_cancel₀ (C6.mesh_pos (b * (g.val + 1))).ne' (add_left_cancel h1)
    exact Fin.ext (by exact_mod_cast add_right_cancel h2)
  rfl

private theorem card_le (d b N : ℕ) :
    Fintype.card (InnerNode d b N) ≤ N * (3 ^ (b * N)) ^ d := by
  have h3 : ∀ p : InnerNode d b N, 3 ^ (b * (p.gen.val + 1)) ≤ 3 ^ (b * N) := fun p =>
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ p.gen.isLt)
  have h := Fintype.card_le_of_injective
    (β := Fin N × (Fin d → Fin (3 ^ (b * N))))
    (fun p : InnerNode d b N => (p.gen, fun i => Fin.castLE (h3 p) (p.idx i))) fun p q hpq => by
      obtain ⟨g, m⟩ := p
      obtain ⟨g', m'⟩ := q
      obtain ⟨hg, hm⟩ := Prod.mk.inj hpq
      obtain rfl : g = g' := hg
      obtain rfl : m = m' := funext fun i => Fin.ext (congrArg Fin.val (congrFun hm i) :)
      rfl
  simpa using h

private theorem count (d b : ℕ) :
    ∃ c : ℝ, ∀ l : ℝ, 1 ≤ l → (Fintype.card (InnerNode d b (nodeDepth l)) : ℝ) ≤ c * l ^ c := by
  refine ⟨max (2 * 4 ^ (b * d)) (2 * (b * d) + 1), fun l hl => ?_⟩
  obtain ⟨-, h2⟩ := NodeScalesExist.proof.2.2 l hl
  set N := nodeDepth l
  have hN : (N : ℝ) ≤ 2 * l := by
    refine le_trans ?_ h2
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have h4 : (3 : ℝ) ^ N ≤ 4 * l ^ 2 := by
    calc (3 : ℝ) ^ N ≤ 4 ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
      _ = ((2 : ℝ) ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * l) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 * l ^ 2 := by ring
  have h5 : ((3 : ℝ) ^ (b * N)) ^ d ≤ 4 ^ (b * d) * l ^ (2 * (b * d)) := by
    have e : ((3 : ℝ) ^ (b * N)) ^ d = (3 ^ N) ^ (b * d) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    rw [e, pow_mul l, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 _
  calc (Fintype.card (InnerNode d b N) : ℝ) ≤ N * ((3 : ℝ) ^ (b * N)) ^ d := by
        exact_mod_cast card_le d b N
    _ ≤ (2 * l) * (4 ^ (b * d) * l ^ (2 * (b * d))) :=
        mul_le_mul hN h5 (by positivity) (by positivity)
    _ = (2 * 4 ^ (b * d)) * l ^ (2 * (b * d) + 1) := by rw [pow_succ]; ring
    _ ≤ _ := by
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity)
          (le_trans (by positivity) (le_max_left _ _))
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hl ?_
        push_cast
        exact le_max_right _ _

end NodeCubes

theorem NodeCubes.proof : NodeCubes.Stmt := fun d b =>
  ⟨fun _ p => NodeCubes.cube_eq_sub p ▸ C6.descendant_sub 0 _ p.idx,
    fun N j D hj hjN hD hs => by
      obtain ⟨p, hp, hc⟩ := NodeCubes.exists_node (N := N) hj hjN hD hs
      exact ⟨p, ⟨hp, hc⟩, fun q hq =>
        NodeCubes.node_eq (hq.1.trans hp.symm) (hq.2.trans hc.symm)⟩,
    NodeCubes.count d b⟩

end HDHC
