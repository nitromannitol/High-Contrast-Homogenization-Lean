module

public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Exterior.FrameBoxCount

/-!
# The boxes of Section 10

`ThinData.box j y` is the set of the integer points of the real box `ThinData.realBox j y`, whose
sides are `8 j U^{9/10}` along `e 0` and `8 j U^{9/20}` across. These boxes are finite, have at most
`(8 j + 2)⁴ U^{9/4}` cells, are nested and swallow neighborhoods.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF.ThinData

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The real box of which `box j y` is the set of integer points. -/
noncomputable def realBox (j : ℝ) (y : Vec 4) : Set (Vec 4) :=
  {x | |vecDot (D.e 0) (x - y)| ≤ 4 * j * D.F.U ^ (9 / 10 : ℝ) ∧
    ∀ i, i ≠ 0 → |vecDot (D.e i) (x - y)| ≤ 4 * j * D.F.U ^ (9 / 20 : ℝ)}

theorem mem_box_iff (j : ℝ) (y : Vec 4) (z : Fin 4 → ℤ) :
    z ∈ D.box j y ↔ intVec z ∈ realBox D j y :=
  Iff.rfl

/-- The exponent of `U` in the side of the box along `e i`. -/
noncomputable def boxExp (i : Fin 4) : ℝ := if i = 0 then 9 / 10 else 9 / 20

theorem mem_realBox_iff (j : ℝ) (y x : Vec 4) :
    x ∈ realBox D j y ↔ ∀ i, |vecDot (D.e i) (x - y)| ≤ 4 * j * D.F.U ^ boxExp i := by
  constructor
  · rintro ⟨h0, h⟩ i
    by_cases hi : i = 0
    · subst hi
      simpa [boxExp] using h0
    · simpa [boxExp, hi] using h i hi
  · intro h
    refine ⟨by simpa [boxExp] using h 0, fun i hi => ?_⟩
    simpa [boxExp, hi] using h i

theorem le_rpow_boxExp (hU : 1 ≤ D.F.U) (i : Fin 4) :
    D.F.U ^ (9 / 20 : ℝ) ≤ D.F.U ^ boxExp i := by
  refine Real.rpow_le_rpow_of_exponent_le hU ?_
  unfold boxExp
  split <;> norm_num

theorem box_mono (hU : 0 ≤ D.F.U) {j j' : ℝ} (h : j ≤ j') (y : Vec 4) :
    D.box j y ⊆ D.box j' y := by
  rintro z ⟨h0, h1⟩
  refine ⟨h0.trans ?_, fun i hi => (h1 i hi).trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (Real.rpow_nonneg hU _)

theorem mem_box_add (j : ℝ) (y : Vec 4) (z k : Fin 4 → ℤ) :
    z + k ∈ D.box j (y + intVec k) ↔ z ∈ D.box j y := by
  have h : intVec (z + k) - (y + intVec k) = intVec z - y := by
    funext i
    simp only [intVec, Pi.sub_apply, Pi.add_apply, Int.cast_add]
    ring
  simp only [HDHC.ThinData.box, Set.mem_ofPred_eq, h]

/-! ## The frame -/

section Frame

variable (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
include he

theorem finite_box (j : ℝ) (y : Vec 4) : (D.box j y).Finite :=
  (finite_frameBox he y fun i => 4 * j * D.F.U ^ boxExp i).subset fun z hz =>
    (mem_realBox_iff D j y _).1 ((mem_box_iff D j y z).1 hz)

theorem ncard_box_le (hU : 1 ≤ D.F.U) {j : ℝ} (hj : 0 ≤ j) (y : Vec 4) :
    ((D.box j y).ncard : ℝ) ≤ (8 * j + 2) ^ 4 * D.F.U ^ (9 / 4 : ℝ) := by
  have hU0 : 0 < D.F.U := lt_of_lt_of_le one_pos hU
  have h0 : ∀ i, 0 ≤ 4 * j * D.F.U ^ boxExp i := fun i =>
    mul_nonneg (by linarith only [hj]) (Real.rpow_nonneg hU0.le _)
  have hfin := finite_box D he j y
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine (card_frameBox_le he y h0 (s := hfin.toFinset) fun z hz =>
    (mem_realBox_iff D j y _).1 ((mem_box_iff D j y z).1 (hfin.mem_toFinset.1 hz))).trans ?_
  have h1 : ∀ i, 2 * (4 * j * D.F.U ^ boxExp i + 1) ≤ (8 * j + 2) * D.F.U ^ boxExp i := by
    intro i
    have : 1 ≤ D.F.U ^ boxExp i :=
      Real.one_le_rpow hU (by unfold boxExp; split <;> norm_num)
    nlinarith only [this, hj]
  refine (Finset.prod_le_prod₀ (fun i _ => by linarith only [h0 i]) fun i _ => h1 i).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos hU0]
  congr 2
  simp only [boxExp, Fin.sum_univ_four]
  norm_num [Fin.ext_iff]

theorem latticeNbhd_box_subset (hU : 1 ≤ D.F.U) {j j' : ℝ} {ρ : ℕ}
    (h : (ρ : ℝ) ≤ 2 * (j' - j) * D.F.U ^ (9 / 20 : ℝ)) (y : Vec 4) :
    latticeNbhd ρ (D.box j y) ⊆ D.box j' y := by
  rintro z ⟨z', hz', hd⟩
  rw [mem_box_iff D, mem_realBox_iff D]
  rw [mem_box_iff D, mem_realBox_iff D] at hz'
  have hj : 0 ≤ j' - j := by
    have hpos : 0 < D.F.U ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hU) _
    have : 0 ≤ 2 * (j' - j) * D.F.U ^ (9 / 20 : ℝ) := (Nat.cast_nonneg ρ).trans h
    have := nonneg_of_mul_nonneg_left this hpos
    linarith only [this]
  intro i
  have h1 : |vecDot (D.e i) (intVec z - intVec z')| ≤ 2 * ρ := by
    refine abs_frame_le_two_mul he i (Nat.cast_nonneg ρ) fun k => ?_
    simp only [Pi.sub_apply, intVec]
    exact_mod_cast hd k
  have h2 : vecDot (D.e i) (intVec z - y) =
      vecDot (D.e i) (intVec z - intVec z') + vecDot (D.e i) (intVec z' - y) := by
    simp only [vecDot, ← Finset.sum_add_distrib, Pi.sub_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 : 2 * (ρ : ℝ) ≤ 4 * (j' - j) * D.F.U ^ boxExp i := by
    have := mul_le_mul_of_nonneg_left (le_rpow_boxExp D hU i) hj
    linarith only [h, this]
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  have := hz' i
  linarith only [h1, h3, this]

omit he in
/-- Two cells with a common terminal are neighbors. -/
private theorem abs_sub_le_one_of_glue_eq {z z' : Fin 4 → ℤ} {a a' : Terminal 4 n}
    (h : glue z' a' = glue z a) (k : Fin 4) : |z' k - z k| ≤ 1 := by
  have h1 := congrArg (fun x : Contact 4 n => x.1 k) h
  have key : ∀ (w : Fin 4 → ℤ) (b : Terminal 4 n),
      (glue w b).1 k ≤ w k ∧ w k - 1 ≤ (glue w b).1 k := by
    intro w b
    unfold glue
    dsimp only
    split
    · omega
    · rw [Pi.sub_apply, Pi.single_apply]
      split <;> omega
  have h2 := key z a
  have h3 := key z' a'
  rw [abs_le]
  omega

theorem contactsOf_subset_innerContacts (hU : 1 ≤ D.F.U) {j j' : ℝ} {ρ : ℕ}
    (h : (ρ : ℝ) + 1 ≤ 2 * (j' - j) * D.F.U ^ (9 / 20 : ℝ)) (y : Vec 4) :
    contactsOf n (latticeNbhd ρ (D.box j y)) ⊆ innerContacts n (D.box j' y) := by
  rintro x ⟨z, ⟨z₀, hz₀, hd⟩, a, rfl⟩ z' a' h'
  refine latticeNbhd_box_subset D he hU (ρ := ρ + 1) (by push_cast; exact h) y ⟨z₀, hz₀, fun k => ?_⟩
  have h1 := abs_sub_le_one_of_glue_eq h' k
  have h2 := hd k
  rw [abs_le] at h1 h2 ⊢
  push_cast
  omega

/-- A terminal is within `1` of its cell in each coordinate of the frame. -/
private theorem abs_frame_point_sub_le (i : Fin 4) (z : Fin 4 → ℤ) (a : Terminal 4 n) (y : Vec 4) :
    |vecDot (D.e i) ((glue z a).point - y) - vecDot (D.e i) (intVec z - y)| ≤ 1 := by
  have h : vecDot (D.e i) ((glue z a).point - y) - vecDot (D.e i) (intVec z - y) =
      vecDot (D.e i) a.point := by
    rw [glue_point]
    simp only [vecDot, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  have := abs_frame_le_two_mul he i (v := a.point) (r := 1 / 2) (by norm_num)
    fun k => Terminal.point_mem a k
  linarith only [this]

theorem point_mem_realBox (hU : 1 ≤ D.F.U) {j j' : ℝ}
    (h : 1 ≤ 4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ)) {y : Vec 4} {z : Fin 4 → ℤ} {a : Terminal 4 n}
    (hz : z ∈ D.box j y) : (glue z a).point ∈ realBox D j' y := by
  rw [mem_box_iff D, mem_realBox_iff D] at hz
  rw [mem_realBox_iff D]
  intro i
  have hj : 0 ≤ j' - j := by
    have hpos : 0 < D.F.U ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hU) _
    have : 0 ≤ 4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ) := zero_le_one.trans h
    have := nonneg_of_mul_nonneg_left this hpos
    linarith only [this]
  have h1 := abs_frame_point_sub_le D he i z a y
  have h2 := mul_le_mul_of_nonneg_left (le_rpow_boxExp D hU i) hj
  have h3 := abs_sub_abs_le_abs_sub (vecDot (D.e i) ((glue z a).point - y))
    (vecDot (D.e i) (intVec z - y))
  have := hz i
  linarith only [h, h1, h2, h3, this]

theorem mem_box_of_point (hU : 1 ≤ D.F.U) {j j' : ℝ}
    (h : 1 ≤ 4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ)) {y : Vec 4} {z : Fin 4 → ℤ} {a : Terminal 4 n}
    (hx : (glue z a).point ∈ realBox D j y) : z ∈ D.box j' y := by
  rw [mem_realBox_iff D] at hx
  rw [mem_box_iff D, mem_realBox_iff D]
  intro i
  have hj : 0 ≤ j' - j := by
    have hpos : 0 < D.F.U ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hU) _
    have : 0 ≤ 4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ) := zero_le_one.trans h
    have := nonneg_of_mul_nonneg_left this hpos
    linarith only [this]
  have h1 := abs_frame_point_sub_le D he i z a y
  have h2 := mul_le_mul_of_nonneg_left (le_rpow_boxExp D hU i) hj
  have h3 := abs_sub_abs_le_abs_sub (vecDot (D.e i) (intVec z - y))
    (vecDot (D.e i) ((glue z a).point - y))
  rw [abs_sub_comm] at h1
  have := hx i
  linarith only [h, h1, h2, h3, this]

end Frame

end HDHC.ExtF.ThinData
