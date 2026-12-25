module

public import HDHC.Proofs.Exterior.SlabBoxes
public import HDHC.Proofs.CellFour.NodeCubes.Points

/-!
# Closed cells against the boxes of Section 10, and the cutoff between two boxes
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF.CollarDecay

variable {n b N : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The terminals and nodes of a cell lie in the closed cell. -/
theorem vertex_point_mem (q : RefinedVertex 4 n b N) : q.point ∈ closedCell 4 := by
  rcases q with a | i
  · exact Terminal.point_mem a
  · exact NodeCubes.innerPoint_mem i

variable (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
include he

/-- A vector of the closed cell has coordinates at most `1` in the frame. -/
theorem abs_frame_cell_le {p : Vec 4} (hp : p ∈ closedCell 4) (i : Fin 4) :
    |vecDot (D.e i) p| ≤ 1 := by
  have := abs_frame_le_two_mul he i (v := p) (r := 1 / 2) (by norm_num) hp
  linarith only [this]

omit he in
/-- A larger box contains the unit neighborhood, in the frame, of a smaller one. -/
theorem add_mem_realBox (hU : 1 ≤ D.F.U) {j j' : ℝ}
    (h : 1 ≤ 4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ)) {y x v : Vec 4}
    (hx : x ∈ ExtF.ThinData.realBox D j y) (hv : ∀ i, |vecDot (D.e i) v| ≤ 1) :
    x + v ∈ ExtF.ThinData.realBox D j' y := by
  rw [ExtF.ThinData.mem_realBox_iff D] at hx ⊢
  intro i
  have hj : 0 ≤ j' - j := by
    have hpos : 0 < D.F.U ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hU) _
    have : 0 ≤ 4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ) := zero_le_one.trans h
    have := nonneg_of_mul_nonneg_left this hpos
    linarith only [this]
  have h1 : vecDot (D.e i) (x + v - y) = vecDot (D.e i) (x - y) + vecDot (D.e i) v := by
    simp only [vecDot, ← Finset.sum_add_distrib, Pi.sub_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 := mul_le_mul_of_nonneg_left (ExtF.ThinData.le_rpow_boxExp D hU i) hj
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  linarith only [h, h2, hx i, hv i]

/-- A cutoff between two boxes, Lipschitz at the scale of the short sides. -/
theorem exists_boxCutoff (hU : 1 ≤ D.F.U) {j j' : ℝ} (h : j < j') (y : Vec 4) :
    ∃ ξ : Vec 4 → ℝ, (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
      (∀ x ∈ ExtF.ThinData.realBox D j y, ξ x = 1) ∧
      (∀ x, ξ x ≠ 0 → x ∈ ExtF.ThinData.realBox D j' y) ∧
      ∀ x x', |ξ x - ξ x'| ≤ eucDist x x' / (4 * (j' - j) * D.F.U ^ (9 / 20 : ℝ)) := by
  have hU0 : 0 < D.F.U := lt_of_lt_of_le one_pos hU
  have hw : ∀ i, 0 < 4 * D.F.U ^ ExtF.ThinData.boxExp i := fun i =>
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hU0 _)
  have hw0 : 0 < 4 * D.F.U ^ (9 / 20 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hU0 _)
  set r : Vec 4 → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty
    (fun i => |vecDot (D.e i) (x - y)| / (4 * D.F.U ^ ExtF.ThinData.boxExp i)) with hr
  have hmem : ∀ (t : ℝ) (x : Vec 4), x ∈ ExtF.ThinData.realBox D t y ↔ r x ≤ t := by
    intro t x
    rw [ExtF.ThinData.mem_realBox_iff D, hr]
    dsimp only
    rw [Finset.sup'_le_iff]
    refine ⟨fun h i _ => ?_, fun h i => ?_⟩
    · rw [div_le_iff₀ (hw i)]
      linarith only [h i]
    · have := h i (Finset.mem_univ i)
      rw [div_le_iff₀ (hw i)] at this
      linarith only [this]
  have hlip : ∀ x x', r x - r x' ≤ eucDist x x' / (4 * D.F.U ^ (9 / 20 : ℝ)) := by
    intro x x'
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h1 : |vecDot (D.e i) (x - x')| ≤ eucDist x x' := abs_frame_le he i (x - x')
    have h2 : vecDot (D.e i) (x - y) =
        vecDot (D.e i) (x - x') + vecDot (D.e i) (x' - y) := by
      simp only [vecDot, ← Finset.sum_add_distrib, Pi.sub_apply]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 : |vecDot (D.e i) (x - y)| / (4 * D.F.U ^ ExtF.ThinData.boxExp i) ≤
        |vecDot (D.e i) (x - x')| / (4 * D.F.U ^ ExtF.ThinData.boxExp i) +
          |vecDot (D.e i) (x' - y)| / (4 * D.F.U ^ ExtF.ThinData.boxExp i) := by
      rw [← add_div, h2]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (hw i).le
    refine h3.trans (add_le_add ?_ ?_)
    · exact div_le_div₀ (Real.sqrt_nonneg _) h1 hw0
        (mul_le_mul_of_nonneg_left (ExtF.ThinData.le_rpow_boxExp D hU i) (by norm_num))
    · exact Finset.le_sup'
        (fun i => |vecDot (D.e i) (x' - y)| / (4 * D.F.U ^ ExtF.ThinData.boxExp i))
        (Finset.mem_univ i)
  have hsymm : ∀ x x' : Vec 4, eucDist x x' = eucDist x' x := by
    intro x x'
    unfold eucDist vecNormSq vecDot
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
  have hjj : 0 < j' - j := sub_pos.2 h
  refine ⟨fun x => max 0 (min 1 ((j' - r x) / (j' - j))), fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x x' => ?_⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · have h1 : 1 ≤ (j' - r x) / (j' - j) := by
      rw [le_div_iff₀ hjj, one_mul]
      linarith only [(hmem j x).1 hx]
    simp only [min_eq_left h1, max_eq_right zero_le_one]
  · refine (hmem j' x).2 (le_of_not_gt fun hlt => hx ?_)
    have h1 : (j' - r x) / (j' - j) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) hjj.le
    exact max_eq_left ((min_le_right _ _).trans h1)
  · have h1 : |r x - r x'| ≤ eucDist x x' / (4 * D.F.U ^ (9 / 20 : ℝ)) := by
      rw [abs_le]
      refine ⟨?_, hlip x x'⟩
      have := hlip x' x
      rw [hsymm x' x] at this
      linarith only [this]
    have h2 : |max 0 (min 1 ((j' - r x) / (j' - j))) - max 0 (min 1 ((j' - r x') / (j' - j)))| ≤
        |(j' - r x) / (j' - j) - (j' - r x') / (j' - j)| := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
    refine h2.trans ?_
    have h3 : (j' - r x) / (j' - j) - (j' - r x') / (j' - j) = -(r x - r x') / (j' - j) := by ring
    rw [h3, abs_div, abs_neg, abs_of_pos hjj]
    refine (div_le_div_of_nonneg_right h1 hjj.le).trans_eq ?_
    rw [div_div]
    ring_nf

end HDHC.ExtF.CollarDecay
