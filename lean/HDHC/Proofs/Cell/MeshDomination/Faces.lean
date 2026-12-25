module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Defs.Cube.Sanity
public import HDHC.Defs.Foundation

/-!
# The squares of a unit cell as parts of its surface

Helpers for `MeshDomination.Stmt` and `MeshLimit.Stmt`, Proposition `c:l2.2`. The surface measure of
a unit cell on the square of a terminal is the `(d-1)`-dimensional measure of the square, so two
neighboring cells give the same measure on their common square; the outer normal there is the normal
of the terminal.
-/

public section

open MeasureTheory

namespace HDHC.MeshDomination

variable {d n : ℕ}

/-- The position `z + x.point` of the terminal `x` of the cell `C_z`. -/
theorem position_unitCell (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell z).position x = intVec z + x.point := by
  change intVec z + (1 : ℝ) • x.point = _
  rw [one_smul]

theorem mem_square_iff (z : Fin d → ℤ) (x : Terminal d n) (y : Vec d) :
    y ∈ (unitCell z).square x ↔
      y x.dir = (intVec z + x.point) x.dir ∧
        ∀ j ≠ x.dir, |y j - (intVec z + x.point) j| < mesh n / 2 := by
  rw [← position_unitCell]
  change (_ ∧ ∀ j ≠ x.dir, _ < (unitCell z).side * mesh n / 2) ↔ _
  simp only [show (unitCell z).side = 1 from rfl, one_mul]

theorem unitCell_isNondegenerate (z : Fin d → ℤ) : (unitCell z).toBox.IsNondegenerate := by
  intro i
  change intVec z i - 1 / 2 < intVec z i + 1 / 2
  linarith

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_le_one (n : ℕ) : mesh n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- The coordinate of a terminal across its face. -/
theorem point_dir (z : Fin d → ℤ) (x : Terminal d n) :
    (intVec z + x.point) x.dir = intVec z x.dir + x.sign / 2 := by
  simp [Terminal.point]

/-- A coordinate of a terminal along its face lies at least half a mesh inside the cell. -/
theorem point_bounds (x : Terminal d n) {j : Fin d} (h : j ≠ x.dir) :
    -(1 / 2) ≤ x.point j - mesh n / 2 ∧ x.point j + mesh n / 2 ≤ 1 / 2 := by
  have hk : ((x.idx ⟨j, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ n := by
    exact_mod_cast (x.idx ⟨j, h⟩).isLt
  have h0 : (0 : ℝ) ≤ (x.idx ⟨j, h⟩ : ℕ) := Nat.cast_nonneg _
  have hm := mesh_pos n
  have h3 : (3 : ℝ) ^ n * mesh n = 1 := by
    unfold mesh; exact mul_inv_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hk hm.le
  have h2 := mul_nonneg h0 hm.le
  rw [h3] at h1
  simp only [Terminal.point, dite_eq_right h]
  constructor <;> linarith

/-- The other coordinates of the points of a square. -/
def squareBase (z : Fin d → ℤ) (x : Terminal d n) : Set ({j : Fin d // j ≠ x.dir} → ℝ) :=
  Set.univ.pi fun j => Set.Ioo ((intVec z + x.point) j - mesh n / 2)
    ((intVec z + x.point) j + mesh n / 2)

theorem measurableSet_square (z : Fin d → ℤ) (x : Terminal d n) :
    MeasurableSet ((unitCell z).square x) := by
  have h : (unitCell z).square x =
      {y | y x.dir = (intVec z + x.point) x.dir} ∩
        ⋂ j, ⋂ _ : j ≠ x.dir, {y | |y j - (intVec z + x.point) j| < mesh n / 2} := by
    ext y
    simp only [mem_square_iff, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [h]
  refine (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt ((measurable_pi_apply j).sub_const _).norm measurable_const

/-- **The surface measure on a square** is the measure of the square in its plane. -/
theorem surface_restrict_square (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell z).toBox.surface.restrict ((unitCell z).square x) =
      (volume.restrict (squareBase z x)).map
        (facePoint x.dir ((intVec z + x.point) x.dir)) := by
  set O := (unitCell z).toBox with hO
  set t := (intVec z + x.point) x.dir with ht
  have hlohi : ∀ i, O.lo i = intVec z i - 1 / 2 ∧ O.hi i = intVec z i + 1 / 2 := fun i =>
    ⟨rfl, rfl⟩
  have htv : t = O.hi x.dir ∧ x.sign = 1 ∨ t = O.lo x.dir ∧ x.sign = -1 := by
    rw [ht, point_dir, (hlohi _).1, (hlohi _).2]
    unfold Terminal.sign
    cases x.positive
    · right; norm_num; ring
    · left; norm_num
  have hpre : facePoint x.dir t ⁻¹' (unitCell z).square x = squareBase z x := by
    ext y
    rw [Set.mem_preimage, mem_square_iff, facePoint_self, ← ht]
    simp only [true_and, squareBase, Set.mem_univ_pi, Set.mem_Ioo, abs_sub_lt_iff]
    constructor
    · intro h j
      have := h j.1 j.2
      rw [facePoint_ne _ _ _ j.2] at this
      constructor <;> linarith [this.1, this.2]
    · intro h j hj
      rw [facePoint_ne _ _ _ hj]
      have := h ⟨j, hj⟩
      constructor <;> linarith [this.1, this.2]
  have hsub : squareBase z x ⊆ O.faceBase x.dir := by
    intro y hy j _
    have h1 := hy j (Set.mem_univ j)
    have h2 := point_bounds x j.2
    have h3 : (intVec z + x.point) j.1 = intVec z j.1 + x.point j.1 := rfl
    change y j ∈ Set.Ioo (O.lo j.1) (O.hi j.1)
    rw [(hlohi _).1, (hlohi _).2]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hface : (O.faceMeasure x.dir t).restrict ((unitCell z).square x) =
      (volume.restrict (squareBase z x)).map (facePoint x.dir t) := by
    rw [Box.faceMeasure, Measure.restrict_map (measurable_facePoint _ _)
      (measurableSet_square z x), hpre, Measure.restrict_restrict_of_subset hsub]
  -- the other faces do not meet the square
  have hzero : ∀ i s, (i ≠ x.dir ∨ s ≠ t) → (s = O.hi i ∨ s = O.lo i) →
      (O.faceMeasure i s).restrict ((unitCell z).square x) = 0 := by
    intro i s hne hs
    rw [Measure.restrict_eq_zero, Box.faceMeasure,
      Measure.map_apply (measurable_facePoint _ _) (measurableSet_square z x),
      Measure.restrict_apply ((measurable_facePoint _ _) (measurableSet_square z x))]
    refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := volume))
    obtain ⟨hy1, hy2⟩ := hy
    rw [Set.mem_preimage, mem_square_iff, ← ht] at hy1
    by_cases hi : i = x.dir
    · subst hi
      rw [facePoint_self] at hy1
      exact (hne.resolve_left (fun h => h rfl)) hy1.1
    · have h1 := hy2 ⟨x.dir, Ne.symm hi⟩ (Set.mem_univ _)
      rw [facePoint_ne _ _ _ (Ne.symm hi)] at hy1
      have h2 := hy1.1
      rcases htv with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1.2.ne (h2.trans h3)
      · exact h1.1.ne' (h2.trans h3)
  have hsum : O.surface.restrict ((unitCell z).square x) =
      ∑ i, ((O.faceMeasure i (O.hi i)).restrict ((unitCell z).square x) +
        (O.faceMeasure i (O.lo i)).restrict ((unitCell z).square x)) := by
    ext s hs
    simp only [Measure.restrict_apply hs, Box.surface, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.add_apply]
  have hne : O.lo x.dir ≠ O.hi x.dir := (unitCell_isNondegenerate z x.dir).ne
  rw [hsum, Finset.sum_eq_single x.dir]
  · rcases htv with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← h, hface, hzero x.dir (O.lo x.dir) (Or.inr (h ▸ hne)) (Or.inr rfl), add_zero]
    · rw [← h, hface, hzero x.dir (O.hi x.dir) (Or.inr (h ▸ hne.symm)) (Or.inl rfl), zero_add]
  · intro i _ hi
    rw [hzero i _ (Or.inl hi) (Or.inl rfl), hzero i _ (Or.inl hi) (Or.inr rfl), add_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The two names of a shared terminal give the same position. -/
theorem position_step (z : Fin d → ℤ) (x : Terminal d n) :
    intVec (z + x.step) + x.opposite.point = intVec z + x.point := by
  rw [← Terminal.point_sub_normal, ← Terminal.intVec_step]
  funext j
  simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_add]
  ring

theorem square_step (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell (z + x.step)).square x.opposite = (unitCell z).square x := by
  ext y
  rw [mem_square_iff, mem_square_iff, position_step]
  rfl

/-- Two neighboring cells induce the same measure on their common square. -/
theorem surface_restrict_step (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell (z + x.step)).toBox.surface.restrict
        ((unitCell (z + x.step)).square x.opposite) =
      (unitCell z).toBox.surface.restrict ((unitCell z).square x) := by
  rw [surface_restrict_square, surface_restrict_square]
  have h : squareBase (z + x.step) x.opposite = squareBase z x := by
    change (Set.univ.pi fun j : {j : Fin d // j ≠ x.dir} => Set.Ioo
      ((intVec (z + x.step) + x.opposite.point) j - mesh n / 2)
      ((intVec (z + x.step) + x.opposite.point) j + mesh n / 2)) = _
    rw [position_step]
    rfl
  rw [h]
  change Measure.map (facePoint x.dir ((intVec (z + x.step) + x.opposite.point) x.dir)) _ = _
  rw [position_step]
  rfl

/-- On the square of a terminal the outer normal of the cell is the normal of the terminal. -/
theorem outerNormal_square (z : Fin d → ℤ) (x : Terminal d n) {y : Vec d}
    (hy : y ∈ (unitCell z).square x) : (unitCell z).toBox.outerNormal y = x.normal := by
  rw [mem_square_iff] at hy
  funext i
  have hlo : (unitCell z).toBox.lo i = intVec z i - 1 / 2 := rfl
  have hhi : (unitCell z).toBox.hi i = intVec z i + 1 / 2 := rfl
  unfold Box.outerNormal
  rw [hlo, hhi]
  by_cases h : i = x.dir
  · subst h
    have h1 := hy.1
    rw [point_dir] at h1
    have h2 : x.normal x.dir = x.sign := by simp [Terminal.normal]
    rw [h2, h1]
    unfold Terminal.sign
    cases x.positive
    · rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num; ring)]
      norm_num
    · rw [ite_eq_left (by norm_num)]
      norm_num
  · have h1 := hy.2 i h
    have h2 := point_bounds x h
    have h3 : (intVec z + x.point) i = intVec z i + x.point i := rfl
    rw [abs_sub_lt_iff, h3] at h1
    have h4 : x.normal i = 0 := by simp [Terminal.normal, h]
    rw [h4, ite_eq_right (by intro h5; linarith [h1.1, h2.2]),
      ite_eq_right (by intro h5; linarith [h1.2, h2.1])]

/-- The surface of a unit cell has the area `2 d`. -/
theorem surface_real_univ (z : Fin d → ℤ) :
    (unitCell z).toBox.surface.real Set.univ = 2 * d := by
  have h : ∀ i t, (unitCell z).toBox.faceMeasure i t Set.univ = 1 := by
    intro i t
    rw [Box.faceMeasure_univ]
    refine Finset.prod_eq_one fun j _ => ?_
    change ENNReal.ofReal (intVec z j + 1 / 2 - (intVec z j - 1 / 2)) = 1
    rw [show intVec z j + 1 / 2 - (intVec z j - 1 / 2) = 1 by ring, ENNReal.ofReal_one]
  have h2 : (unitCell z).toBox.surface Set.univ = 2 * d := by
    simp only [Box.surface, Measure.coe_finsetSum, Finset.sum_apply, Measure.add_apply, h,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [measureReal_def, h2]
  simp

end HDHC.MeshDomination
