module

public import HDHC.Statements.Foundation.ResponseCells
public import HDHC.Proofs.Foundation.ResponsePartition

/-!
# Proof of `ResponseCells.Stmt`

The `(2 l + 1) ^ d` unit cells are disjoint, lie in `Q_{2l+1}` and have its volume.
-/

public section

namespace HDHC

theorem ResponseCells.proof : ResponseCells.Stmt := by
  intro d _ a l b
  set S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(l : ℤ)) l with hS
  set L : ℝ := ((2 * l + 1 : ℕ) : ℝ) with hL
  have hL0 : 0 < L := by positivity
  have hcard : S.card = (2 * l + 1) ^ d := by
    have h : ((l : ℤ) + 1 - -(l : ℤ)).toNat = 2 * l + 1 := by omega
    rw [hS, Fintype.card_piFinset]
    simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := ResponsePartition.responseForm_le_of_tiling a (centeredCube d L) hL0
    (fun z : S => unitCell z.1) (fun _ => one_pos) (fun z => ?_) (fun z w hzw => ?_) ?_ b
  · refine h.trans_eq ?_
    change ∑ z : S, (1 / L) ^ d * responseForm (unitCell z.1).toSet a.field b =
      (L ^ d)⁻¹ * ∑ z ∈ S, responseForm (unitCell z).toSet a.field b
    rw [Finset.sum_coe_sort S fun z => (1 / L) ^ d * responseForm (unitCell z).toSet a.field b,
      ← Finset.mul_sum, div_pow, one_pow, one_div]
  · refine ResponsePartition.toSet_subset fun i => ?_
    have hz := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 z.2 i)
    have h1 : |((z.1 i : ℤ) : ℝ)| ≤ (l : ℝ) := by exact_mod_cast abs_le.2 hz
    change |((z.1 i : ℤ) : ℝ) - 0| + 1 / 2 ≤ L / 2
    rw [sub_zero, hL]
    push_cast
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_injective.ne hzw)
    refine ResponsePartition.toSet_disjoint ⟨i, ?_⟩
    have h1 : (1 : ℝ) ≤ |((z.1 i : ℤ) : ℝ) - ((w.1 i : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
    change ((1 : ℝ) + 1) / 2 ≤ |((z.1 i : ℤ) : ℝ) - ((w.1 i : ℤ) : ℝ)|
    linarith
  · change ∑ _z : S, (1 : ℝ) ^ d = L ^ d
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard, one_pow, nsmul_eq_mul,
      mul_one, Nat.cast_pow]

end HDHC
