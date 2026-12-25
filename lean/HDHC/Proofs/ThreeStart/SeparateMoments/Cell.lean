module

public import HDHC.Defs.Network.CellFacts
public import HDHC.Defs.Walk.Pairs

/-!
# One cell: face means, slope and moment

Helper for `SeparateMoments.Stmt`. The slope of a voltage is the difference of its means over
opposite faces, the moment of a current of total zero is its pairing with the coordinate functions.
-/

@[expose] public section

noncomputable section

open Matrix

namespace HDHC.T4

variable {d n : ℕ}

/-- The mean of `v` over the face of the cell in the direction `i` on the side `e`. -/
def faceMean (i : Fin d) (e : Bool) (v : Terminal d n → ℝ) : ℝ :=
  contactArea d n * ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), v ⟨i, e, s⟩

theorem sum_terminal (g : Terminal d n → ℝ) :
    ∑ a, g a = ∑ i, ∑ e : Bool, ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), g ⟨i, e, s⟩ := by
  rw [← (Terminal.equivSigma d n).symm.sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem contactArea_mul_card (i : Fin d) :
    contactArea d n * (Fintype.card ({j : Fin d // j ≠ i} → Fin (3 ^ n)) : ℝ) = 1 := by
  have h : Fintype.card ({j : Fin d // j ≠ i} → Fin (3 ^ n)) = (3 ^ n) ^ (d - 1) := by
    simp [Fintype.card_subtype_compl]
  rw [h, contactArea, mesh]
  push_cast
  rw [inv_pow]
  exact inv_mul_cancel₀ (by positivity)

theorem faceMean_const (i : Fin d) (e : Bool) (c : ℝ) :
    faceMean (n := n) i e (fun _ => c) = c := by
  rw [faceMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    contactArea_mul_card, one_mul]

theorem faceMean_add (i : Fin d) (e : Bool) (v w : Terminal d n → ℝ) :
    faceMean i e (fun a => v a + w a) = faceMean i e v + faceMean i e w := by
  simp only [faceMean, Finset.sum_add_distrib, mul_add]

theorem faceMean_sub (i : Fin d) (e : Bool) (v w : Terminal d n → ℝ) :
    faceMean i e (fun a => v a - w a) = faceMean i e v - faceMean i e w := by
  simp only [faceMean, Finset.sum_sub_distrib, mul_sub]

theorem cellSlope_eq_faceMean (v : Terminal d n → ℝ) (i : Fin d) :
    cellSlope v i = faceMean i true v - faceMean i false v := by
  rw [cellSlope, sum_terminal, Finset.sum_eq_single i]
  · simp only [Fintype.sum_bool, faceMean, Terminal.normal, Terminal.sign, Pi.single_eq_same]
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, neg_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  · intro j _ hj
    simp [Terminal.normal, hj.symm]
  · simp

/-- A transversal coordinate has mean zero over a face. -/
private theorem sum_transversal (i : Fin d) (j : {j : Fin d // j ≠ i}) :
    ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      (-(1 / 2) + (((s j : ℕ) : ℝ) + 1 / 2) * mesh n) = 0 := by
  set f : ({j : Fin d // j ≠ i} → Fin (3 ^ n)) → ℝ :=
    fun s => -(1 / 2) + (((s j : ℕ) : ℝ) + 1 / 2) * mesh n with hf
  have h1 : ∀ s, f (Equiv.piCongrRight (fun _ => Fin.revPerm) s) = -f s := by
    intro s
    have h2 : (((s j).rev : ℕ) : ℝ) = 3 ^ n - 1 - ((s j : ℕ) : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub (s j).isLt]
      push_cast
      ring
    have h3 : (3 : ℝ) ^ n * mesh n = 1 := mul_inv_cancel₀ (by positivity)
    simp only [hf, Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply, h2]
    linear_combination h3
  have h4 := Equiv.sum_comp (Equiv.piCongrRight (fun _ => Fin.revPerm)) f
  simp only [h1, Finset.sum_neg_distrib] at h4
  change ∑ s, f s = 0
  linarith

theorem faceMean_flat (p : Vec d) (i : Fin d) (e : Bool) :
    faceMean (n := n) i e (fun a => vecDot p a.point) = (if e then 1 else -1) * p i / 2 := by
  have h1 : ∀ j, ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      p j * (⟨i, e, s⟩ : Terminal d n).point j =
      if j = i then (Fintype.card ({j : Fin d // j ≠ i} → Fin (3 ^ n)) : ℝ) *
        (p i * ((if e then 1 else -1) / 2)) else 0 := by
    intro j
    by_cases h : j = i
    · subst h
      have h1 : ∀ s : {k : Fin d // k ≠ j} → Fin (3 ^ n),
          (⟨j, e, s⟩ : Terminal d n).point j = (if e then 1 else -1) / 2 := fun s => by
        simp [Terminal.point, Terminal.sign]
      rw [ite_eq_left rfl, Finset.sum_congr rfl fun s _ => by rw [h1 s], Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    · rw [ite_eq_right h]
      simp only [Terminal.point, h, dite_false, ← Finset.mul_sum]
      rw [sum_transversal i ⟨j, h⟩, mul_zero]
  simp only [faceMean, vecDot]
  rw [Finset.sum_comm]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc, contactArea_mul_card, one_mul]
  ring

theorem areaMean_flat (p : Vec d) :
    areaMean (fun a : Terminal d n => vecDot p a.point) = 0 := by
  have h : ∑ a : Terminal d n, contactArea d n * vecDot p a.point = 0 := by
    rw [sum_terminal]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∀ e : Bool, ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
        contactArea d n * vecDot p (⟨i, e, s⟩ : Terminal d n).point =
        (if e then 1 else -1) * p i / 2 := by
      intro e
      rw [← Finset.mul_sum]
      exact faceMean_flat p i e
    simp only [h1, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  simp only [areaMean, smul_eq_mul, h, mul_zero]

theorem sum_faceMean_sq_le (v : Terminal d n → ℝ) :
    ∑ i, ∑ e : Bool, faceMean i e v ^ 2 ≤ areaNormSq v := by
  have h : areaNormSq v = ∑ i, ∑ e : Bool, contactArea d n *
      ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), v ⟨i, e, s⟩ ^ 2 := by
    simp only [areaNormSq, Real.norm_eq_abs, sq_abs]
    rw [sum_terminal]
    simp only [Finset.mul_sum]
  rw [h]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s : {j : Fin d // j ≠ i} → Fin (3 ^ n) => v ⟨i, e, s⟩)
  rw [Finset.card_univ] at h1
  have hω := contactArea_pos d n
  have h2 := contactArea_mul_card (n := n) i
  calc faceMean i e v ^ 2
      ≤ contactArea d n ^ 2 *
          ((Fintype.card ({j : Fin d // j ≠ i} → Fin (3 ^ n)) : ℝ) *
            ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), v ⟨i, e, s⟩ ^ 2) := by
        rw [faceMean, mul_pow]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = contactArea d n * ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), v ⟨i, e, s⟩ ^ 2 := by
        rw [sq, mul_mul_mul_comm, h2, one_mul]

theorem faceMean_sq_le (v : Terminal d n → ℝ) (i : Fin d) (e : Bool) :
    faceMean i e v ^ 2 ≤ areaNormSq v := by
  refine le_trans ?_ (sum_faceMean_sq_le v)
  refine le_trans (Finset.single_le_sum (f := fun e => faceMean i e v ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ e)) ?_
  exact Finset.single_le_sum (f := fun i => ∑ e : Bool, faceMean i e v ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem areaNormSq_flat_le (p : Vec d) :
    areaNormSq (fun a : Terminal d n => vecDot p a.point) ≤ (d : ℝ) ^ 2 / 2 * vecNormSq p := by
  have h1 : ∀ a : Terminal d n, vecDot p a.point ^ 2 ≤ vecNormSq p * ((d : ℝ) / 4) := by
    intro a
    have h2 : vecDot p a.point ^ 2 ≤ (∑ i, p i ^ 2) * ∑ i, a.point i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ∑ i, a.point i ^ 2 ≤ (d : ℝ) / 4 := by
      have h4 : ∀ i, a.point i ^ 2 ≤ 1 / 4 := fun i => by
        have h5 := abs_le.1 (Terminal.point_mem a i)
        nlinarith [h5.1, h5.2]
      refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h6 : ∑ i, p i ^ 2 = vecNormSq p := by
      simp only [vecNormSq, vecDot, sq]
    rw [h6] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left h3 ?_)
    rw [← h6]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [areaNormSq, Real.norm_eq_abs, sq_abs]
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (h1 a) (contactArea_pos d n).le).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_contactArea]
  ring

/-! ## Coordinates from the lower corner -/

/-- The coordinate `ξ_i = x_i + 1/2` from the lower corner of the cell. -/
def corner (i : Fin d) (a : Terminal d n) : ℝ := a.point i + 1 / 2

theorem corner_nonneg (i : Fin d) (a : Terminal d n) : 0 ≤ corner i a := by
  have h := (abs_le.1 (Terminal.point_mem a i)).1
  unfold corner
  linarith

theorem corner_le_one (i : Fin d) (a : Terminal d n) : corner i a ≤ 1 := by
  have h := (abs_le.1 (Terminal.point_mem a i)).2
  unfold corner
  linarith

theorem abs_corner_sub_le (i : Fin d) (a b : Terminal d n) :
    |corner i a - corner i b| ≤ eucDist a.point b.point := by
  have h1 : (a.point i - b.point i) ^ 2 ≤ vecNormSq (a.point - b.point) := by
    have h2 : vecNormSq (a.point - b.point) = ∑ j, (a.point j - b.point j) ^ 2 := by
      simp only [vecNormSq, vecDot, Pi.sub_apply, sq]
    rw [h2]
    exact Finset.single_le_sum (f := fun j => (a.point j - b.point j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : corner i a - corner i b = a.point i - b.point i := by
    unfold corner
    ring
  rw [h3, eucDist]
  refine Real.le_sqrt_of_sq_le ?_
  rwa [sq_abs]

/-- A product of coordinates has a Lipschitz constant at most the number of factors. -/
theorem prod_corner (S : Finset (Fin d)) (a b : Terminal d n) :
    (0 ≤ ∏ i ∈ S, corner i a) ∧ (∏ i ∈ S, corner i a ≤ 1) ∧
      |∏ i ∈ S, corner i a - ∏ i ∈ S, corner i b| ≤ S.card * eucDist a.point b.point := by
  classical
  have h01 : ∀ (S : Finset (Fin d)) (c : Terminal d n),
      0 ≤ ∏ i ∈ S, corner i c ∧ ∏ i ∈ S, corner i c ≤ 1 := fun S c =>
    ⟨Finset.prod_nonneg fun i _ => corner_nonneg i c,
      Finset.prod_le_one₀ (fun i _ => corner_nonneg i c) fun i _ => corner_le_one i c⟩
  refine ⟨(h01 S a).1, (h01 S a).2, ?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have h1 : corner j a * ∏ i ∈ S, corner i a - corner j b * ∏ i ∈ S, corner i b =
        corner j a * (∏ i ∈ S, corner i a - ∏ i ∈ S, corner i b) +
          (corner j a - corner j b) * ∏ i ∈ S, corner i b := by ring
    have h2 : |corner j a| ≤ 1 := by
      rw [abs_of_nonneg (corner_nonneg j a)]
      exact corner_le_one j a
    have h3 : |∏ i ∈ S, corner i b| ≤ 1 := by
      rw [abs_of_nonneg (h01 S b).1]
      exact (h01 S b).2
    have h4 := mul_le_mul h2 ih (abs_nonneg _) zero_le_one
    have h5 := mul_le_mul (abs_corner_sub_le j a b) h3 (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast
    linarith

theorem hasLipBound_prod_corner (S : Finset (Fin d)) :
    HasLipBound (fun a : Terminal d n => ∏ i ∈ S, corner i a) S.card :=
  fun a b => (prod_corner S a b).2.2

theorem cellMoment_eq_dot_corner {h : Terminal d n → ℝ} (hh : IsZeroTotal h) (i : Fin d) :
    cellMoment h i = h ⬝ᵥ fun a => ∏ j ∈ {i}, corner j a := by
  have h1 : ∑ a, h a * (1 / 2) = 0 := by rw [← Finset.sum_mul, hh, zero_mul]
  simp only [cellMoment, dotProduct, Finset.prod_singleton, corner, mul_add,
    Finset.sum_add_distrib, h1, add_zero]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end HDHC.T4
