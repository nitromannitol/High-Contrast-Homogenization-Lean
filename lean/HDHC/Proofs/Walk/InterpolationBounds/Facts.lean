module

public import HDHC.Proofs.Walk.InterpolationBounds.Corner

/-!
# Interpolation and cutoff of voltages

The unconditional clauses of node (6.8) and D6.3: `𝒫f = f` for affine `f` (so `𝒯f = f`), the bounds
of the cutoff `χ_O`, and `|𝒫v| ≤ ‖v‖_{m, N_2(z)}` on `C_z`.
-/

@[expose] public section

open Matrix

namespace HDHC.Interp

variable {d n : ℕ}

/-! ## Cells and corners -/

theorem mem_latticeBox {k : ℕ} {z w : Fin d → ℤ} :
    w ∈ latticeBox k z ↔ ∀ i, z i - k ≤ w i ∧ w i ≤ z i + k := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, forall_and]

theorem self_mem_latticeBox (k : ℕ) (z : Fin d → ℤ) : z ∈ latticeBox k z :=
  mem_latticeBox.2 fun i => by omega

theorem latticeBox_mono {k l : ℕ} (h : k ≤ l) (z : Fin d → ℤ) : latticeBox k z ⊆ latticeBox l z :=
  fun w hw => mem_latticeBox.2 fun i => by
    have := mem_latticeBox.1 hw i
    omega

theorem mem_cornerCells {q w : Fin d → ℤ} : w ∈ cornerCells q ↔ ∀ i, q i - 1 ≤ w i ∧ w i ≤ q i := by
  simp only [cornerCells, Finset.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.one_apply, forall_and]

theorem mem_corners {q z : Fin d → ℤ} :
    q ∈ Finset.Icc z (z + 1) ↔ ∀ i, z i ≤ q i ∧ q i ≤ z i + 1 := by
  simp only [Finset.mem_Icc, Pi.le_def, Pi.add_apply, Pi.one_apply, forall_and]

theorem mem_box_of_corner {q z w : Fin d → ℤ} (hq : q ∈ Finset.Icc z (z + 1))
    (hw : w ∈ cornerCells q) : w ∈ latticeBox 1 z :=
  mem_latticeBox.2 fun i => by
    have h1 := mem_corners.1 hq i
    have h2 := mem_cornerCells.1 hw i
    omega

theorem card_cornerCells (q : Fin d → ℤ) : (cornerCells q).card = 2 ^ d := by
  have h := card_Icc_add_one (q - 1)
  rwa [sub_add_cancel] at h

/-! ## The cutoff -/

theorem cellCutoff_mem (O : Set (Fin d → ℤ)) (y : Vec d) :
    0 ≤ cellCutoff O y ∧ cellCutoff O y ≤ 1 := by
  obtain ⟨z, hz⟩ := exists_mem_closedCell y
  have h : |cellCutoff O y - 1 / 2| ≤ 1 / 2 := by
    refine abs_cornerInterp_sub_le _ hz fun q _ => ?_
    split_ifs <;> norm_num
  have h' := abs_le.1 h
  constructor <;> linarith [h'.1, h'.2]

theorem abs_cellCutoff_le_one (O : Set (Fin d → ℤ)) (y : Vec d) : |cellCutoff O y| ≤ 1 := by
  have h := cellCutoff_mem O y
  rw [abs_of_nonneg h.1]; exact h.2

theorem cellCutoff_eq_one {O : Set (Fin d → ℤ)} {y : Vec d} {z : Fin d → ℤ}
    (hy : y - intVec z ∈ closedCell d) (hz : z ∈ O) : cellCutoff O y = 1 := by
  have h : |cellCutoff O y - 1| ≤ 0 := by
    refine abs_cornerInterp_sub_le _ hy fun q hq => ?_
    have h1 : ∃ w ∈ cornerCells q, w ∈ O :=
      ⟨z, mem_cornerCells.2 (fun i => by have := mem_corners.1 hq i; omega), hz⟩
    rw [ite_eq_left h1, sub_self, abs_zero]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

theorem cellCutoff_eq_zero {O : Set (Fin d → ℤ)} {y : Vec d} {z : Fin d → ℤ}
    (hy : y - intVec z ∈ closedCell d) (hz : z ∉ latticeNbhd 1 O) : cellCutoff O y = 0 := by
  have h : |cellCutoff O y - 0| ≤ 0 := by
    refine abs_cornerInterp_sub_le _ hy fun q hq => ?_
    have h1 : ¬∃ w ∈ cornerCells q, w ∈ O := by
      rintro ⟨w, hw, hwO⟩
      refine hz ⟨w, hwO, fun i => ?_⟩
      have := mem_latticeBox.1 (mem_box_of_corner hq hw) i
      rw [abs_le]; omega
    rw [ite_eq_right h1, sub_self, abs_zero]
  rw [sub_zero] at h
  exact abs_nonpos_iff.1 h

/-- The Lipschitz constant of `χ_O`. -/
def cutoffLip (d : ℕ) : ℝ := 2 ^ (d + 1) * d

theorem one_le_cutoffLip (hd : 1 ≤ d) : 1 ≤ cutoffLip d :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by exact_mod_cast hd)

theorem cellCutoff_lip (O : Set (Fin d → ℤ)) (y y' : Vec d) :
    |cellCutoff O y - cellCutoff O y'| ≤ cutoffLip d * eucDist y y' := by
  obtain ⟨z, hz⟩ := exists_mem_closedCell y
  obtain ⟨z', hz'⟩ := exists_mem_closedCell y'
  refine (abs_cornerInterp_diff_le _ hz hz' (b := 1 / 2) (M := 1 / 2) (by norm_num)
    fun q _ => by split_ifs <;> norm_num).trans ?_
  have h : 0 ≤ (2 : ℝ) ^ (d + 1) * d * eucDist y y' :=
    mul_nonneg (by positivity) (eucDist_nonneg _ _)
  rw [cutoffLip]; linarith

/-! ## The interpolation of a voltage -/

/-- The value of `𝒫v` at the corner `q`. -/
noncomputable def cornerVal (v : Contact d n → ℝ) (q : Fin d → ℤ) : ℝ :=
  (2 ^ d : ℝ)⁻¹ * ∑ z ∈ cornerCells q, areaMean (cellVolt v z)

theorem interp_eq (v : Contact d n → ℝ) : interp v = cornerInterp (cornerVal v) := rfl

theorem abs_cornerVal_sub_le {v : Contact d n → ℝ} {q : Fin d → ℤ} {b M : ℝ}
    (h : ∀ w ∈ cornerCells q, |areaMean (cellVolt v w) - b| ≤ M) : |cornerVal v q - b| ≤ M := by
  have hc : ((cornerCells q).card : ℝ) = 2 ^ d := by rw [card_cornerCells]; norm_num
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have e : cornerVal v q - b = (2 ^ d : ℝ)⁻¹ *
      ∑ w ∈ cornerCells q, (areaMean (cellVolt v w) - b) := by
    rw [cornerVal, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, mul_sub,
      inv_mul_cancel_left₀ h2.ne']
  rw [e, abs_mul, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2, ← hc, ← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

/-- The reflection of a terminal through the center of the cell. -/
private def antipode (a : Terminal d n) : Terminal d n :=
  ⟨a.dir, !a.positive, fun j => (a.idx j).rev⟩

private theorem antipode_antipode (a : Terminal d n) : antipode (antipode a) = a := by
  simp [antipode]

private theorem antipode_point (a : Terminal d n) : (antipode a).point = -a.point := by
  funext j
  have h3 : (3 : ℝ) ^ n * mesh n = 1 := mul_inv_cancel₀ (by positivity)
  by_cases h : j = a.dir
  · subst h
    cases hp : a.positive <;> simp [Terminal.point, Terminal.sign, antipode, hp] <;> norm_num
  · have h1 : (a.idx ⟨j, h⟩ : ℕ) + 1 ≤ 3 ^ n := (a.idx ⟨j, h⟩).isLt
    have h2 : (((a.idx ⟨j, h⟩).rev : ℕ) : ℝ) = 3 ^ n - ((a.idx ⟨j, h⟩ : ℕ) + 1) := by
      rw [Fin.val_rev, Nat.cast_sub h1]; push_cast; ring
    simp only [Terminal.point, antipode, h, dite_false, Pi.neg_apply, h2]
    linear_combination h3

/-- The first moment of the boundary of a cell vanishes. -/
theorem sum_vecDot_point (p : Vec d) :
    ∑ a : Terminal d n, contactArea d n * vecDot p a.point = 0 := by
  have h : ∑ a : Terminal d n, contactArea d n * vecDot p a.point =
      ∑ a : Terminal d n, -(contactArea d n * vecDot p a.point) := by
    have hi : Function.Involutive (antipode (d := d) (n := n)) := fun a => antipode_antipode a
    refine Fintype.sum_equiv (hi.toPerm _) _ _ fun a => ?_
    have e : vecDot p (antipode a).point = -vecDot p a.point := by
      rw [antipode_point]
      simp [vecDot]
    simp only [Function.Involutive.coe_toPerm, e, mul_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem areaMean_affine (hd : 1 ≤ d) (p : Vec d) (e : ℝ) (z : Fin d → ℤ) :
    areaMean (cellVolt (fun x : Contact d n => vecDot p x.point + e) z) =
      vecDot p (intVec z) + e := by
  have h1 : cellVolt (fun x : Contact d n => vecDot p x.point + e) z =
      fun a => (vecDot p (intVec z) + e) + vecDot p a.point := by
    funext a
    simp only [cellVolt, glue_point, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [h1, areaMean_add, areaMean_const hd, add_eq_left, areaMean]
  simp only [smul_eq_mul, sum_vecDot_point, mul_zero]

private theorem sum_cornerCells_coord (q : Fin d → ℤ) (j : Fin d) :
    ∑ w ∈ cornerCells q, (w j : ℝ) = 2 ^ d * ((q j : ℝ) - 1 / 2) := by
  have hm : ∀ w ∈ cornerCells q, q + q - 1 - w ∈ cornerCells q := fun w hw =>
    mem_cornerCells.2 fun i => by
      have := mem_cornerCells.1 hw i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
      omega
  have h : ∑ w ∈ cornerCells q, (w j : ℝ) =
      ∑ w ∈ cornerCells q, ((2 * (q j : ℝ) - 1) - w j) := by
    refine Finset.sum_nbij' (fun w => q + q - 1 - w) (fun w => q + q - 1 - w) hm hm
      (fun w _ => sub_sub_cancel _ _) (fun w _ => sub_sub_cancel _ _) fun w _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    push_cast; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_cornerCells, nsmul_eq_mul] at h
  push_cast at h
  linarith

/-- `𝒫f = f` for affine `f`. -/
theorem interp_affine (hd : 1 ≤ d) (p y : Vec d) (e : ℝ) :
    interp (fun x : Contact d n => vecDot p x.point + e) y = vecDot p y + e := by
  have h : cornerVal (fun x : Contact d n => vecDot p x.point + e) =
      fun q => (∑ j, p j * ((q j : ℝ) - 1 / 2)) + e := by
    funext q
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    have hs : ∑ w ∈ cornerCells q, vecDot p (intVec w) =
        2 ^ d * ∑ j, p j * ((q j : ℝ) - 1 / 2) := by
      simp only [vecDot, intVec]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, sum_cornerCells_coord]; ring
    simp only [cornerVal, areaMean_affine hd, Finset.sum_add_distrib, Finset.sum_const,
      card_cornerCells, nsmul_eq_mul, hs, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_add, inv_mul_cancel_left₀ h2.ne']
  rw [interp_eq, h, cornerInterp_affine]

theorem interp_sub (u v : Contact d n → ℝ) (y : Vec d) :
    interp (fun x => u x - v x) y = interp u y - interp v y := by
  have h : cornerVal (fun x => u x - v x) = fun q => cornerVal u q - cornerVal v q := by
    funext q
    have e : ∀ w, areaMean (cellVolt (fun x => u x - v x) w) =
        areaMean (cellVolt u w) - areaMean (cellVolt v w) := fun w =>
      areaMean_sub (cellVolt u w) (cellVolt v w)
    simp only [cornerVal, e, Finset.sum_sub_distrib, mul_sub]
  simp only [interp_eq]
  rw [h, cornerInterp_sub]

theorem interp_sub_const (hd : 1 ≤ d) (u : Contact d n → ℝ) (b : ℝ) (y : Vec d) :
    interp (fun x => u x - b) y = interp u y - b := by
  have h := interp_affine (n := n) hd 0 y b
  have h0 : ∀ w : Vec d, vecDot (0 : Vec d) w = 0 := fun w => by simp [vecDot]
  simp only [h0, zero_add] at h
  rw [interp_sub u (fun _ => b), h]

theorem transfer_affine (hd : 1 ≤ d) (O : Set (Fin d → ℤ)) (p : Vec d) (e : ℝ) :
    transfer O (fun x : Contact d n => vecDot p x.point + e) =
      fun x => vecDot p x.point + e := by
  funext x
  rw [transfer, interp_affine hd]; ring

theorem transfer_sub (O : Set (Fin d → ℤ)) (u v : Contact d n → ℝ) :
    transfer O (fun x => u x - v x) = fun x => transfer O u x - transfer O v x := by
  funext x
  rw [transfer, transfer, transfer, interp_sub]; ring

theorem transfer_sub_const (hd : 1 ≤ d) (O : Set (Fin d → ℤ)) (u : Contact d n → ℝ) (b : ℝ) :
    transfer O (fun x => u x - b) = fun x => transfer O u x - b := by
  funext x
  rw [transfer, transfer, interp_sub_const hd]; ring

/-! ## Terminals of a cell inside a box -/

theorem glue_injective (w : Fin d → ℤ) : Function.Injective (glue (n := n) w) := by
  rintro ⟨i, p, s⟩ ⟨j, q, t⟩ h
  simp only [glue, Prod.mk.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨h1, rfl, h2⟩ := h
  obtain rfl := eq_of_heq h2
  have : p = q := by
    have h3 := congrFun h1 i
    cases p <;> cases q <;> simp at h3 <;> first | rfl | omega
  rw [this]

theorem glue_fst_mem {w z : Fin d → ℤ} {k : ℕ} (hw : w ∈ latticeBox k z) (a : Terminal d n) :
    (glue w a).1 ∈ latticeBox (k + 1) z := by
  refine mem_latticeBox.2 fun i => ?_
  have h := mem_latticeBox.1 hw i
  have h1 : (glue w a).1 i = w i ∨ (glue w a).1 i = w i - 1 := by
    simp only [glue]
    split_ifs
    · exact Or.inl rfl
    · simp only [Pi.sub_apply, Pi.single_apply]
      split_ifs <;> omega
  push_cast
  rcases h1 with h1 | h1 <;> omega

theorem sum_glue_le {w : Fin d → ℤ} {S : Finset (Fin d → ℤ)}
    (hS : ∀ a : Terminal d n, (glue w a).1 ∈ S) {g : Contact d n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ a, g (glue w a) ≤ ∑ z ∈ S, faceSum z g := by
  classical
  rw [← Finset.sum_image (f := g) (glue_injective w).injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := S ×ˢ Finset.univ) ?_ fun x _ _ => hg x).trans
    (Finset.sum_product _ _ _).le
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_product.2 ⟨hS a, Finset.mem_univ _⟩

/-- `|𝒫v| ≤ ‖v‖_{m, N_2(z)}` on the closed cell `C_z`, if `m ≥ ω`. -/
theorem abs_interp_le_massNorm (hd : 1 ≤ d) {m v : Contact d n → ℝ}
    (hm : ∀ x, contactArea d n ≤ m x) {z : Fin d → ℤ} {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) :
    |interp v y| ≤ √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m x * v x ^ 2) := by
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  have key : ∀ w ∈ latticeBox 1 z, |areaMean (cellVolt v w)| ≤
      √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m x * v x ^ 2) := by
    intro w hw
    refine Real.abs_le_sqrt ?_
    have h1 := norm_areaMean_sq_le hd (cellVolt v w)
    rw [Real.norm_eq_abs, sq_abs] at h1
    refine h1.trans ?_
    have h2 : areaNormSq (cellVolt v w) ≤ ∑ a, m (glue w a) * v (glue w a) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)
    exact h2.trans (sum_glue_le (g := fun x => m x * v x ^ 2) (glue_fst_mem hw)
      fun x => mul_nonneg (hm0 x) (sq_nonneg _))
  have h := abs_cornerInterp_sub_le (cornerVal v) hy (b := 0)
    (M := √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m x * v x ^ 2)) fun q hq =>
      abs_cornerVal_sub_le fun w hw => by
        rw [sub_zero]; exact key w (mem_box_of_corner hq hw)
  rwa [sub_zero] at h

end HDHC.Interp
