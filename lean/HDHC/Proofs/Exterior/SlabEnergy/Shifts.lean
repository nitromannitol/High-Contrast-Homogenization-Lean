module

public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Proofs.Exterior.SlabEnergy.Frame
public import HDHC.Proofs.Exterior.SlabEnergy.Geometry

/-!
# Averaging over the shifts

For Proposition E41: the cells of a slab are divided among centers `y` on a lattice of spacing `r =
U^(9/20)` in the middle hyperplane. A cell of the class of `y` lies in the box of every shifted
center `y + k_a`, where `k_a` is next to `a v` and `1 ≤ a ≤ g = ⌊U^(9/10)⌋`, so the local energy may
be averaged over `a`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The number `g` of shifts. -/
noncomputable def shiftCount : ℕ := ⌊D.F.U ^ (9 / 10 : ℝ)⌋₊

/-- The shift `k_a`. -/
noncomputable def slabShift (a : ℕ) : Fin 4 → ℤ := shiftVec (D.e 0) a

/-- The center of the class `m` in the slab `j`. -/
noncomputable def classCenter (lam : ℝ) (j : ℤ) (m : Fin 4 → ℤ) : Vec 4 :=
  slabCenter D lam j + ∑ i, (D.F.U ^ (9 / 20 : ℝ) * m i) • D.e i

/-- The class of a cell. -/
noncomputable def cellClass (lam : ℝ) (j : ℤ) (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i =>
  if i = 0 then 0
  else round (vecDot (D.e i) (intVec z - slabCenter D lam j) / D.F.U ^ (9 / 20 : ℝ))

/-- The cell `z` is near the center `y`: within `W` along `v` and `r / 2` across. -/
def NearCenter (W : ℝ) (y : Vec 4) (z : Fin 4 → ℤ) : Prop :=
  |vecDot (D.e 0) (intVec z - y)| ≤ W ∧
    ∀ i, i ≠ 0 → |vecDot (D.e i) (intVec z - y)| ≤ D.F.U ^ (9 / 20 : ℝ) / 2

theorem frame_classCenter (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (lam : ℝ) (j : ℤ) (m : Fin 4 → ℤ) (i : Fin 4) (x : Vec 4) :
    vecDot (D.e i) (x - classCenter D lam j m) =
      vecDot (D.e i) (x - slabCenter D lam j) - D.F.U ^ (9 / 20 : ℝ) * m i := by
  have h : vecDot (D.e i) (∑ k, (D.F.U ^ (9 / 20 : ℝ) * m k) • D.e k) =
      D.F.U ^ (9 / 20 : ℝ) * m i := by
    rw [vecDot_eq_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, ← vecDot_eq_dotProduct, ho, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [classCenter, ← sub_sub, vecDot_eq_dotProduct, dotProduct_sub, ← vecDot_eq_dotProduct,
    ← vecDot_eq_dotProduct, h]

/-- Every cell of a slab is near the center of its class. -/
theorem nearCenter_cellClass (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (hU : 0 < D.F.U) {lam : ℝ} {j : ℤ} {z : Fin 4 → ℤ} {W : ℝ}
    (hz : |vecDot (D.e 0) (intVec z - slabCenter D lam j)| ≤ W) :
    NearCenter D W (classCenter D lam j (cellClass D lam j z)) z := by
  have hr : 0 < D.F.U ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hU _
  refine ⟨?_, fun i hi => ?_⟩
  · rw [frame_classCenter D ho, cellClass, ite_eq_left rfl, Int.cast_zero, mul_zero, sub_zero]
    exact hz
  · rw [frame_classCenter D ho, cellClass, ite_eq_right hi]
    set c := vecDot (D.e i) (intVec z - slabCenter D lam j) with hc
    set r := D.F.U ^ (9 / 20 : ℝ) with hrd
    have h1 := abs_sub_round (c / r)
    have h2 : c - r * round (c / r) = r * (c / r - round (c / r)) := by
      rw [mul_sub, mul_div_cancel₀ _ hr.ne']
    rw [h2, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left h1 hr.le).trans_eq (by ring)

/-- The coordinates of a cell relative to the shifted center. -/
theorem abs_frame_shift (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (a : ℕ) (x : Vec 4) (i : Fin 4) :
    |vecDot (D.e i) (x - intVec (slabShift D a)) -
      (vecDot (D.e i) x - if i = 0 then (a : ℝ) else 0)| ≤ 1 := by
  have h := abs_frame_shiftVec_sub_le ho (D.e 0) a i
  have h1 : vecDot (D.e i) (x - intVec (slabShift D a)) -
      (vecDot (D.e i) x - if i = 0 then (a : ℝ) else 0) =
      -vecDot (D.e i) (intVec (shiftVec (D.e 0) a) - (a : ℝ) • D.e 0) := by
    have h2 : (if i = 0 then (a : ℝ) else 0) = (a : ℝ) * vecDot (D.e i) (D.e 0) := by
      rw [ho i 0, mul_ite, mul_one, mul_zero]
    rw [h2, slabShift]
    simp only [vecDot_eq_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  rw [h1, abs_neg]
  exact h

theorem intVec_sub_shift (z k : Fin 4 → ℤ) (y : Vec 4) :
    intVec (z - k) - y = intVec z - (y + intVec k) := by
  funext i
  simp only [intVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub]
  ring

/-- A cell near `y` lies in the box of every shifted center. -/
theorem sub_slabShift_mem_box (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    {W : ℝ} {y : Vec 4} {z : Fin 4 → ℤ} (hz : NearCenter D W y z) {a : ℕ}
    (ha : a ≤ shiftCount D) (hW : W + 1 ≤ 3 * D.F.U ^ (9 / 10 : ℝ))
    (hr : 1 ≤ D.F.U ^ (9 / 20 : ℝ)) (hU : 0 ≤ D.F.U) :
    z - slabShift D a ∈ D.box 1 y := by
  have hag : (a : ℝ) ≤ D.F.U ^ (9 / 10 : ℝ) :=
    le_trans (by exact_mod_cast ha) (Nat.floor_le (Real.rpow_nonneg hU _))
  have hx : intVec (z - slabShift D a) - y = (intVec z - y) - intVec (slabShift D a) := by
    rw [intVec_sub_shift, ← sub_sub]
  have key : ∀ i, |vecDot (D.e i) (intVec (z - slabShift D a) - y)| ≤
      |vecDot (D.e i) (intVec z - y) - if i = 0 then (a : ℝ) else 0| + 1 := by
    intro i
    have h := abs_frame_shift D ho a (intVec z - y) i
    rw [← hx] at h
    have := abs_sub_abs_le_abs_sub (vecDot (D.e i) (intVec (z - slabShift D a) - y))
      (vecDot (D.e i) (intVec z - y) - if i = 0 then (a : ℝ) else 0)
    linarith only [this, h]
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 := key 0
    rw [ite_eq_left rfl] at h1
    have h2 := abs_sub (vecDot (D.e 0) (intVec z - y)) (a : ℝ)
    rw [Nat.abs_cast] at h2
    linarith only [h1, h2, hz.1, hag, hW]
  · have h1 := key i
    rw [ite_eq_right hi, sub_zero] at h1
    linarith only [h1, hz.2 i hi, hr]

/-- A cell is near `y` after only boundedly many of the shifts. -/
theorem card_shifts_le (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    {W : ℝ} (hW : 0 ≤ W) (y : Vec 4) (w : Fin 4 → ℤ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, NearCenter D W y (w + slabShift D a)) : (s.card : ℝ) ≤ 2 * W + 3 := by
  set c := vecDot (D.e 0) (intVec w - y) with hc
  have h1 : ∀ a ∈ s, (a : ℝ) ∈ Set.Icc (-W - 1 - c) (W + 1 - c) := by
    intro a ha
    have h2 := (hs a ha).1
    have h3 := abs_frame_shiftVec_sub_le ho (D.e 0) a 0
    have h4 : vecDot (D.e 0) (intVec (w + slabShift D a) - y) =
        c + (a : ℝ) + vecDot (D.e 0) (intVec (shiftVec (D.e 0) a) - (a : ℝ) • D.e 0) := by
      have h5 : intVec (w + slabShift D a) = intVec w + intVec (shiftVec (D.e 0) a) := by
        funext i; simp [intVec, slabShift]
      have h6 : vecDot (D.e 0) (D.e 0) = 1 := by rw [ho 0 0, ite_eq_left rfl]
      rw [vecDot_eq_dotProduct] at h6
      rw [hc, h5]
      simp only [vecDot_eq_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul,
        smul_eq_mul, h6]
      ring
    rw [h4, abs_le] at h2
    rw [abs_le] at h3
    exact ⟨by linarith only [h2.1, h3.2], by linarith only [h2.2, h3.1]⟩
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]; linarith only [hW]
  have hsub : s ⊆ Finset.Icc (s.min' h) (s.max' h) := fun a ha =>
    Finset.mem_Icc.2 ⟨s.min'_le a ha, s.le_max' a ha⟩
  have h2 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h2
  have h3 := s.min'_le_max' h
  have h4 : (s.card : ℝ) ≤ (s.max' h : ℝ) + 1 - s.min' h := by
    have h5 : (s.card : ℝ) ≤ ((s.max' h + 1 - s.min' h : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h5
  have h6 := (h1 _ (s.min'_mem h)).1
  have h7 := (h1 _ (s.max'_mem h)).2
  linarith only [h4, h6, h7]

/-- Cells of the boxes around the shifted centers of two far classes are not near. -/
theorem not_latticeNear_of_classes (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (hr : 2 ≤ D.F.U ^ (9 / 20 : ℝ)) (hU : 0 ≤ D.F.U) {lam : ℝ} {j : ℤ} {m m' : Fin 4 → ℤ}
    {i : Fin 4} (hi : i ≠ 0) (hm : 60 ≤ |m i - m' i|) {a b : ℕ} {z z' : Fin 4 → ℤ}
    (hz : z ∈ D.box 7 (classCenter D lam j m + intVec (slabShift D a)))
    (hz' : z' ∈ D.box 7 (classCenter D lam j m' + intVec (slabShift D b))) :
    ¬latticeNear 4 2 z z' := by
  intro hnear
  set r := D.F.U ^ (9 / 20 : ℝ) with hrd
  have hv : ‖intVec z - intVec z'‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    have h1 : |z k - z' k| ≤ 1 := by
      have h2 := hnear k
      have h3 : ((2 : ℕ) : ℤ) = 2 := rfl
      omega
    rw [Real.norm_eq_abs, Pi.sub_apply]
    simpa [intVec] using (show |((z k : ℝ)) - z' k| ≤ 1 by exact_mod_cast h1)
  have h2 := abs_frame_le_two_mul_norm ho i (intVec z - intVec z')
  have hrz := hz.2 i hi
  have hrz' := hz'.2 i hi
  have key : ∀ (m : Fin 4 → ℤ) (a : ℕ) (z : Fin 4 → ℤ),
      |vecDot (D.e i) (intVec z - (classCenter D lam j m + intVec (slabShift D a))) -
        (vecDot (D.e i) (intVec z - slabCenter D lam j) - r * m i)| ≤ 1 := by
    intro m a z
    have h := abs_frame_shift D ho a (intVec z - classCenter D lam j m) i
    rwa [ite_eq_right hi, sub_zero, sub_sub, frame_classCenter D ho] at h
  have h3 := key m a z
  have h4 := key m' b z'
  have h5 : vecDot (D.e i) (intVec z - intVec z') =
      vecDot (D.e i) (intVec z - slabCenter D lam j) -
        vecDot (D.e i) (intVec z' - slabCenter D lam j) := by
    simp only [vecDot_eq_dotProduct, dotProduct_sub]
    ring
  have h6 : 60 * r ≤ |r * m i - r * m' i| := by
    have h7 : (60 : ℝ) ≤ |(m i : ℝ) - m' i| := by exact_mod_cast hm
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hU _), mul_comm r]
    exact mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hU _)
  rw [abs_le] at h3 h4 hrz hrz' h2
  have h8 : |r * m i - r * m' i| ≤ 56 * r + 4 := by
    rw [abs_le]
    constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5, hrz.1, hrz.2,
      hrz'.1, hrz'.2, hv]
  linarith only [h6, h8, hr]

/-- The contacts of the cells of the box `6` around a shifted center are in the region where the
datum is linear. -/
theorem contacts_box_subset_region (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hl : ∀ i, 0 < D.eig i)
    (ht : 0 < D.timeLength) (hU : 0 ≤ D.F.U) {W : ℝ} {y : Vec 4} {z : Fin 4 → ℤ}
    (hz : NearCenter D W y z) {a : ℕ} (ha : a ≤ shiftCount D) {R : ℝ} (hR : 0 < R)
    (X : Fin 4 → ℝ) (hzx : ∀ i, |vecDot (D.e i) (intVec z - D.x₀)| ≤ X i)
    (h0 : X 0 + W + 25 * D.F.U ^ (9 / 10 : ℝ) + 3 ≤ R * (D.timeLength * √(D.eig 0)) / 4)
    (h1 : ∀ i, i ≠ 0 →
      X i + 25 * D.F.U ^ (9 / 20 : ℝ) + 3 ≤ R * (D.timeLength * √(D.eig i)) / 4) :
    ∀ c ∈ contactsOf n (D.box 6 (y + intVec (slabShift D a))), c.point ∈ D.region R := by
  rintro c ⟨z', hz', b, rfl⟩
  refine mem_region_of_abs_frame_le D hM ho he hl ht hR fun i => ?_
  have hag : (a : ℝ) ≤ D.F.U ^ (9 / 10 : ℝ) :=
    le_trans (by exact_mod_cast ha) (Nat.floor_le (Real.rpow_nonneg hU _))
  have hsplit : vecDot (D.e i) ((glue z' b).point - D.x₀) =
      vecDot (D.e i) ((glue z' b).point - intVec z') +
        vecDot (D.e i) (intVec z' - (y + intVec (slabShift D a))) +
        vecDot (D.e i) (intVec (slabShift D a)) - vecDot (D.e i) (intVec z - y) +
        vecDot (D.e i) (intVec z - D.x₀) := by
    simp only [vecDot_eq_dotProduct, dotProduct_sub, dotProduct_add]
    ring
  have h2 := abs_le.1 (abs_frame_glue_sub_le ho z' b i)
  have h3 := abs_le.1 (abs_frame_shiftVec_sub_le ho (D.e 0) a i)
  have h4 := abs_le.1 (hzx i)
  have h5 : vecDot (D.e i) (intVec (shiftVec (D.e 0) a) - (a : ℝ) • D.e 0) =
      vecDot (D.e i) (intVec (slabShift D a)) - if i = 0 then (a : ℝ) else 0 := by
    have h6 : (if i = 0 then (a : ℝ) else 0) = (a : ℝ) * vecDot (D.e i) (D.e 0) := by
      rw [ho i 0, mul_ite, mul_one, mul_zero]
    rw [h6, slabShift]
    simp only [vecDot_eq_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [h5] at h3
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl] at h3
    have h7 := abs_le.1 hz'.1
    have h8 := abs_le.1 hz.1
    refine le_trans ?_ h0
    rw [hsplit, abs_le]
    exact ⟨by linarith only [h2.1, h3.1, h4.1, h7.1, h8.2, ha0, hag],
      by linarith only [h2.2, h3.2, h4.2, h7.2, h8.1, hag]⟩
  · rw [ite_eq_right hi, sub_zero] at h3
    have h7 := abs_le.1 (hz'.2 i hi)
    have h8 := abs_le.1 (hz.2 i hi)
    have hr0 : 0 ≤ D.F.U ^ (9 / 20 : ℝ) := Real.rpow_nonneg hU _
    refine le_trans ?_ (h1 i hi)
    rw [hsplit, abs_le]
    exact ⟨by linarith only [h2.1, h3.1, h4.1, h7.1, h8.2, hr0],
      by linarith only [h2.2, h3.2, h4.2, h7.2, h8.1, hr0]⟩

end HDHC.ExtF

end
