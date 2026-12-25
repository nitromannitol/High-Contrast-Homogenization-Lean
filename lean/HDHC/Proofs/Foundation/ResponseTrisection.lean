module

public import HDHC.Statements.Foundation.ResponseTrisection
public import HDHC.Proofs.Foundation.ResponsePartition

/-!
# Proof of `ResponseTrisection.Stmt`

The `3 ^ d` thirds of `Q` are disjoint, lie in `Q` and have its volume.
-/

public section

namespace HDHC

theorem ResponseTrisection.proof : ResponseTrisection.Stmt := by
  intro d _ a Q hQ b
  have hs : 0 < Q.side / 3 := by positivity
  have h := ResponsePartition.responseForm_le_of_tiling a Q hQ (fun e => Q.third e)
    (fun _ => hs) (fun e => ?_) (fun e e' hee => ?_) ?_ b
  · refine h.trans_eq ?_
    change ∑ e, (Q.side / 3 / Q.side) ^ d * responseForm (Q.third e).toSet a.field b = _
    have h1 : Q.side / 3 / Q.side = 3⁻¹ := by field_simp
    rw [← Finset.mul_sum, h1, inv_pow]
  · refine ResponsePartition.toSet_subset fun i => ?_
    change |Q.center i + (((e i : ℕ) : ℝ) - 1) * (Q.side / 3) - Q.center i| + Q.side / 3 / 2 ≤
      Q.side / 2
    have h1 : |((e i : ℕ) : ℝ) - 1| ≤ 1 := by
      have h2 : ((e i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (e i).isLt
      have h3 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hs]
    have h4 := mul_le_mul_of_nonneg_right h1 hs.le
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hee
    refine ResponsePartition.toSet_disjoint ⟨i, ?_⟩
    change (Q.side / 3 + Q.side / 3) / 2 ≤
      |Q.center i + (((e i : ℕ) : ℝ) - 1) * (Q.side / 3) -
        (Q.center i + (((e' i : ℕ) : ℝ) - 1) * (Q.side / 3))|
    have h1 : (1 : ℝ) ≤ |((e i : ℕ) : ℝ) - ((e' i : ℕ) : ℝ)| := by
      have h2 : ((e i : ℕ) : ℤ) - ((e' i : ℕ) : ℤ) ≠ 0 := by
        have := Fin.val_ne_of_ne hi
        omega
      exact_mod_cast Int.one_le_abs h2
    have h3 : Q.center i + (((e i : ℕ) : ℝ) - 1) * (Q.side / 3) -
        (Q.center i + (((e' i : ℕ) : ℝ) - 1) * (Q.side / 3)) =
          (((e i : ℕ) : ℝ) - ((e' i : ℕ) : ℝ)) * (Q.side / 3) := by ring
    rw [h3, abs_mul, abs_of_pos hs]
    have h4 := mul_le_mul_of_nonneg_right h1 hs.le
    linarith
  · change ∑ _e : Fin d → Fin 3, (Q.side / 3) ^ d = Q.side ^ d
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
    congr 1
    push_cast
    ring

end HDHC
