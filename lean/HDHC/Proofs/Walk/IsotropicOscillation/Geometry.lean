module

public import HDHC.Defs.Walk.Space
public import HDHC.Defs.Network.Facts

/-!
# Lattice paths and area means

Helpers for `IsotropicOscillation.Stmt`: a path of adjacent cells from `0` to `z`, the box of two
adjacent cells, and the bounds of means by the area norm.
-/

public section

open Matrix

namespace HDHC.W9

variable {d n : ℕ}

/-- A path of adjacent cells from `0` to `z` with at most `d |z|_∞` steps. -/
theorem exists_path (z : Fin d → ℤ) : ∃ (L : ℕ) (p : ℕ → Fin d → ℤ),
    p 0 = 0 ∧ p L = z ∧ L ≤ d * latticeSize z ∧
    ∀ i < L, ∃ j, p (i + 1) = p i + Pi.single j 1 ∨ p i = p (i + 1) + Pi.single j 1 := by
  have key : ∀ (L : ℕ) (z : Fin d → ℤ), ∑ j, (z j).natAbs = L → ∃ p : ℕ → Fin d → ℤ,
      p 0 = 0 ∧ p L = z ∧
      ∀ i < L, ∃ j, p (i + 1) = p i + Pi.single j 1 ∨ p i = p (i + 1) + Pi.single j 1 := by
    intro L
    induction L with
    | zero =>
      intro z hz
      refine ⟨fun _ => 0, rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      funext j
      have := Finset.sum_eq_zero_iff.1 hz j (Finset.mem_univ j)
      simp only [Pi.zero_apply]
      omega
    | succ L ih =>
      intro z hz
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        simp [h] at hz
      set z' : Fin d → ℤ := Function.update z j (z j - (z j).sign) with hz'
      have hsum : ∑ i, (z' i).natAbs = L := by
        have h1 := Finset.sum_erase_add Finset.univ (fun i => (z i).natAbs) (Finset.mem_univ j)
        have h2 := Finset.sum_erase_add Finset.univ (fun i => (z' i).natAbs) (Finset.mem_univ j)
        have h3 : ∑ i ∈ Finset.univ.erase j, (z' i).natAbs =
            ∑ i ∈ Finset.univ.erase j, (z i).natAbs :=
          Finset.sum_congr rfl fun i hi => by
            rw [hz', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have h4 : (z' j).natAbs + 1 = (z j).natAbs := by
          rw [hz', Function.update_self]
          rcases lt_or_gt_of_ne hj with h | h
          · rw [Int.sign_eq_neg_one_of_neg h]; omega
          · rw [Int.sign_eq_one_of_pos h]; omega
        omega
      obtain ⟨p, hp0, hpL, hp⟩ := ih z' hsum
      refine ⟨fun i => if i ≤ L then p i else z, by simpa using hp0, by simp, fun i hi => ?_⟩
      by_cases h : i < L
      · simp only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
        exact hp i h
      · have hiL : i = L := by omega
        subst hiL
        simp only [le_refl, ite_true, ite_eq_right (Nat.not_succ_le_self i), hpL]
        refine ⟨j, ?_⟩
        rcases lt_or_gt_of_ne hj with h | h
        · right
          funext k
          by_cases hk : k = j
          · subst hk
            simp [hz', Int.sign_eq_neg_one_of_neg h]
          · simp [hz', hk]
        · left
          funext k
          by_cases hk : k = j
          · subst hk
            simp [hz', Int.sign_eq_one_of_pos h]
          · simp [hz', hk]
  obtain ⟨p, h0, h1, h2⟩ := key _ z rfl
  refine ⟨_, p, h0, h1, ?_, h2⟩
  refine (Finset.sum_le_card_nsmul Finset.univ _ (latticeSize z) fun j _ => ?_).trans
    (by simp)
  exact Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ j)

/-- The box spanned by two adjacent cells consists of these two cells. -/
theorem eq_or_eq_of_mem_edgeBox {w w' y : Fin d → ℤ} {j : Fin d}
    (h : w' = w + Pi.single j 1 ∨ w = w' + Pi.single j 1)
    (hy : y ∈ Finset.Icc (w ⊓ w') (w ⊔ w')) : y = w ∨ y = w' := by
  rw [Finset.mem_Icc] at hy
  have hne : ∀ i, i ≠ j → w i = w' i ∧ y i = w i := by
    intro i hi
    have h1 := hy.1 i
    have h2 := hy.2 i
    simp only [Pi.inf_apply, Pi.sup_apply] at h1 h2
    have h3 : w i = w' i := by
      rcases h with h | h <;> simp [h, hi]
    rw [h3, min_self] at h1
    rw [h3, max_self] at h2
    exact ⟨h3, by omega⟩
  have h1 := hy.1 j
  have h2 := hy.2 j
  simp only [Pi.inf_apply, Pi.sup_apply] at h1 h2
  have h3 : y j = w j ∨ y j = w' j := by
    rcases h with h | h <;>
    · have := congrFun h j
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      omega
  refine h3.imp (fun h4 => funext fun i => ?_) (fun h4 => funext fun i => ?_) <;>
    by_cases hi : i = j
  · rw [hi, h4]
  · exact (hne i hi).2
  · rw [hi, h4]
  · rw [(hne i hi).2, (hne i hi).1]

theorem edgeBox_side {w w' : Fin d → ℤ} {j : Fin d}
    (h : w' = w + Pi.single j 1 ∨ w = w' + Pi.single j 1) (i : Fin d) :
    (w ⊔ w') i - (w ⊓ w') i ≤ 1 := by
  have h1 : 0 ≤ (Pi.single j 1 : Fin d → ℤ) i ∧ (Pi.single j 1 : Fin d → ℤ) i ≤ 1 := by
    by_cases hi : i = j
    · simp [hi]
    · simp [hi]
  simp only [Pi.inf_apply, Pi.sup_apply]
  rcases h with h | h <;>
  · have := congrFun h i
    simp only [Pi.add_apply] at this
    omega

theorem sq_areaMean_le (hd : 1 ≤ d) (f : Terminal d n → ℝ) : areaMean f ^ 2 ≤ areaNormSq f := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_areaMean_sq_le hd f

/-- The total area of the positive faces is `d`. -/
theorem sum_area_facePlace : ∑ _s : FacePlace d n, contactArea d n = (d : ℝ) := by
  let e : Terminal d n ≃ Bool × FacePlace d n :=
    { toFun := fun a => (a.positive, ⟨a.dir, a.idx⟩)
      invFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := sum_contactArea d n
  have h2 : ∑ _x : Terminal d n, contactArea d n =
      ∑ _p : Bool × FacePlace d n, contactArea d n :=
    Equiv.sum_comp e fun _ => contactArea d n
  rw [h2, Fintype.sum_prod_type, Fintype.sum_bool] at h
  linarith

/-- The mean over `P_z` differs from a number by at most the area norm on `∂C_z`. -/
theorem sq_boxMean_sub_le (hd : 1 ≤ d) (v : Contact d n → ℝ) (z : Fin d → ℤ) (b : ℝ) :
    (boxMean {z} v - b) ^ 2 ≤ areaNormSq fun a => cellVolt v z a - b := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hω := contactArea_pos d n
  set g : FacePlace d n → ℝ := fun s => v (z, s) - b with hg
  have h1 : boxMean {z} v - b = (d : ℝ)⁻¹ * ∑ s, contactArea d n * g s := by
    simp only [boxMean, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton,
      faceSum, hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_area_facePlace]
    rw [inv_mul_cancel_left₀ hd0]
  have h2 : (∑ s, contactArea d n * g s) ^ 2 ≤ d * ∑ s, contactArea d n * g s ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : FacePlace d n => √(contactArea d n)) (fun s => √(contactArea d n) * g s)
    simpa only [← mul_assoc, Real.mul_self_sqrt hω.le, mul_pow, Real.sq_sqrt hω.le,
      sum_area_facePlace] using h
  have h3 : ∑ s, contactArea d n * g s ^ 2 ≤ areaNormSq fun a => cellVolt v z a - b := by
    let e : FacePlace d n → Terminal d n := fun s => ⟨s.1, true, s.2⟩
    have he : Function.Injective e := by
      rintro ⟨i, s⟩ ⟨i', s'⟩ h
      simp only [e, Terminal.mk.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h]
    have h4 : ∀ s, contactArea d n * g s ^ 2 =
        contactArea d n * ‖cellVolt v z (e s) - b‖ ^ 2 := by
      intro s
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    rw [Finset.sum_congr rfl fun s _ => h4 s, areaNormSq,
      ← Finset.sum_image (f := fun a => contactArea d n * ‖cellVolt v z a - b‖ ^ 2) he.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have h5 : 0 ≤ ∑ s, contactArea d n * g s ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hω.le (sq_nonneg _)
  calc (boxMean {z} v - b) ^ 2 = ((d : ℝ)⁻¹) ^ 2 * (∑ s, contactArea d n * g s) ^ 2 := by
        rw [h1, mul_pow]
    _ ≤ ((d : ℝ)⁻¹) ^ 2 * (d * ∑ s, contactArea d n * g s ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (d : ℝ)⁻¹ * ∑ s, contactArea d n * g s ^ 2 := by field_simp
    _ ≤ 1 * ∑ s, contactArea d n * g s ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd1) h5
    _ ≤ _ := by rw [one_mul]; exact h3

end HDHC.W9
