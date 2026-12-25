module

public import HDHC.Proofs.Walk.StationaryParts.Faces

/-!
# The difference of the means of the two faces of a cell

Helpers of packet W7, for the bound `|p|² ≤ (2K)^c U e_t`. The mean over the positive face normal to
`e_i` minus the mean over the negative one does not see constants, is `p_i` for the voltage `p · x`,
and its square is at most twice the area norm.
-/

@[expose] public section

open Matrix

namespace HDHC.WalkW7

variable {d n : ℕ}

/-- The difference of the means of `w` over the two faces normal to `e_i`. -/
noncomputable def faceDiff (i : Fin d) (w : Terminal d n → ℝ) : ℝ :=
  ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
    contactArea d n * (w ⟨i, true, idx⟩ - w ⟨i, false, idx⟩)

theorem sum_contactArea_face (i : Fin d) :
    ∑ _idx : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n = 1 := by
  have h : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, h, Fintype.card_fin, nsmul_eq_mul,
    contactArea, mesh, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    mul_inv_cancel₀ (by positivity), one_pow]

theorem faceDiff_sub_const (i : Fin d) (w : Terminal d n → ℝ) (c : ℝ) :
    faceDiff i (fun a => w a - c) = faceDiff i w := by
  simp only [faceDiff, sub_sub_sub_cancel_right]

theorem faceDiff_add (i : Fin d) (w w' : Terminal d n → ℝ) :
    faceDiff i (fun a => w a + w' a) = faceDiff i w + faceDiff i w' := by
  simp only [faceDiff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem faceDiff_vecDot_point (i : Fin d) (p : Vec d) :
    faceDiff i (fun a : Terminal d n => vecDot p a.point) = p i := by
  have h : ∀ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      vecDot p (⟨i, true, idx⟩ : Terminal d n).point -
        vecDot p (⟨i, false, idx⟩ : Terminal d n).point = p i := by
    intro idx
    have h1 := Terminal.point_sub_normal (⟨i, true, idx⟩ : Terminal d n)
    have h2 : (⟨i, true, idx⟩ : Terminal d n).opposite = ⟨i, false, idx⟩ := rfl
    rw [h2] at h1
    rw [← h1]
    simp only [vecDot, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub, sub_sub_cancel]
    simp [Terminal.normal, Terminal.sign, Pi.single_apply]
  simp only [faceDiff, h]
  rw [← Finset.sum_mul, sum_contactArea_face, one_mul]

theorem faceDiff_sq_le (i : Fin d) (w : Terminal d n → ℝ) :
    faceDiff i w ^ 2 ≤ 2 * areaNormSq w := by
  have hω := (contactArea_pos d n).le
  have h1 : faceDiff i w ^ 2 ≤ ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      contactArea d n * (w ⟨i, true, idx⟩ - w ⟨i, false, idx⟩) ^ 2 := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun idx => contactArea d n * (w ⟨i, true, idx⟩ - w ⟨i, false, idx⟩))
      (f := fun _ => contactArea d n)
      (g := fun idx => contactArea d n * (w ⟨i, true, idx⟩ - w ⟨i, false, idx⟩) ^ 2)
      (fun _ _ => hω) (fun _ _ => mul_nonneg hω (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))
    rwa [sum_contactArea_face, one_mul] at this
  have h2 : areaNormSq w =
      ∑ j : Fin d, ∑ idx : {k : Fin d // k ≠ j} → Fin (3 ^ n),
        (contactArea d n * w ⟨j, true, idx⟩ ^ 2 + contactArea d n * w ⟨j, false, idx⟩ ^ 2) := by
    rw [areaNormSq, sum_terminal, Fintype.sum_sigma]
    simp only [Real.norm_eq_abs, sq_abs]
  have h3 : ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
        (contactArea d n * w ⟨i, true, idx⟩ ^ 2 + contactArea d n * w ⟨i, false, idx⟩ ^ 2) ≤
      areaNormSq w := by
    rw [h2]
    exact Finset.single_le_sum
      (f := fun j => ∑ idx : {k : Fin d // k ≠ j} → Fin (3 ^ n),
        (contactArea d n * w ⟨j, true, idx⟩ ^ 2 + contactArea d n * w ⟨j, false, idx⟩ ^ 2))
      (fun j _ => Finset.sum_nonneg fun idx _ =>
        add_nonneg (mul_nonneg hω (sq_nonneg _)) (mul_nonneg hω (sq_nonneg _)))
      (Finset.mem_univ i)
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 zero_le_two))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ => ?_
  have h4 : 0 ≤ contactArea d n * (w ⟨i, true, idx⟩ + w ⟨i, false, idx⟩) ^ 2 :=
    mul_nonneg hω (sq_nonneg _)
  linear_combination h4

end HDHC.WalkW7
