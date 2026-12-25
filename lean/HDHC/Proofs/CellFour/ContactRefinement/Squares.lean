module

public import HDHC.Proofs.Cell.BoxPoincare.Cube
public import HDHC.Proofs.Cell.CellContacts
public import HDHC.Proofs.Cell.PatchPairing.Geometry

/-!
# The squares of the contacts as faces of small cubes

Each square of side `e = 3^{-k}` on the boundary of the cell at the origin is a face of a cube of
side `e` in the cell. The cubes of one face are disjoint, and they lie within `e` of the boundary.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace HDHC.CellB.ContactRefinement

variable {d k : ℕ}

/-- The cell at the origin. -/
abbrev cell (d : ℕ) : Cube d := unitCell 0

theorem position_eq (x : Terminal d k) : (cell d).position x = x.point := by
  have h : intVec (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [intVec]
  simp [cell, Cube.position, unitCell, h]

theorem cell_lo (i : Fin d) : (cell d).toBox.lo i = -(1 / 2) := by
  rw [cell, C6.cell_lo]
  simp [C6.base]

theorem cell_hi (i : Fin d) : (cell d).toBox.hi i = 1 / 2 := by
  rw [cell, C6.cell_hi]
  simp only [C6.base, Pi.zero_apply, Int.cast_zero]
  norm_num

theorem cell_nondegenerate : (cell d).toBox.IsNondegenerate := C6.cell_nondeg 0

theorem cell_closedSet : (cell d).toBox.closedSet = closedCell d := by
  ext y
  simp only [Box.closedSet, closedCell, mem_ofPred_eq, cell_lo, cell_hi, abs_le]

theorem point_mem_closedCell (x : Terminal d k) : x.point ∈ closedCell d := by
  have h := C6.position_mem_square (0 : Fin d → ℤ) x
  have h' : x.point ∈ (cell d).toBox.closedSet := by
    rw [← position_eq]
    exact (C6.square_subset_cell_boundary 0 x h).1
  rwa [cell_closedSet] at h'

/-- The cube of side `e` in the cell with the square of `x` as a face. -/
@[expose] noncomputable def faceCube (x : Terminal d k) : Cube d :=
  ⟨fun j => if j = x.dir then x.sign * (1 - mesh k) / 2 else x.point j, mesh k⟩

theorem faceCube_mem_other {x : Terminal d k} {y : Vec d} (hy : y ∈ (faceCube x).toSet)
    {j : Fin d} (h : j ≠ x.dir) :
    -(1 / 2) + (x.idx ⟨j, h⟩ : ℕ) * mesh k < y j ∧
      y j < -(1 / 2) + ((x.idx ⟨j, h⟩ : ℕ) + 1) * mesh k := by
  have h' := hy j
  have hp : x.point j = -(1 / 2) + ((x.idx ⟨j, h⟩ : ℕ) + 1 / 2) * mesh k := by
    simp [Terminal.point, h]
  simp only [faceCube, ite_eq_right h, hp] at h'
  constructor <;> linarith [h'.1, h'.2]

theorem faceCube_mem_dir {x : Terminal d k} {y : Vec d} (hy : y ∈ (faceCube x).toSet) :
    1 / 2 - mesh k < |y x.dir| ∧ |y x.dir| < 1 / 2 := by
  have h' := hy x.dir
  have h1 := C6.mesh_le_one k
  simp only [faceCube, ↓reduceIte] at h'
  cases h : x.positive
  · simp only [Terminal.sign, h, Bool.false_eq_true, ite_false] at h'
    exact ⟨lt_of_lt_of_le (by linarith [h'.2]) (neg_le_abs _),
      abs_lt.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩
  · simp only [Terminal.sign, h, ite_true] at h'
    exact ⟨lt_of_lt_of_le (by linarith [h'.1]) (le_abs_self _),
      abs_lt.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩

theorem faceCube_subset (x : Terminal d k) : (faceCube x).toSet ⊆ (cell d).toBox.toSet := by
  intro y hy j
  rw [cell_lo, cell_hi]
  by_cases h : j = x.dir
  · subst h
    exact abs_lt.1 (faceCube_mem_dir hy).2
  · have h' := faceCube_mem_other hy h
    have hm := C6.mesh_pos k
    have h1 : ((x.idx ⟨j, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ k := by exact_mod_cast (x.idx ⟨j, h⟩).2
    have h2 := mul_le_mul_of_nonneg_right h1 hm.le
    rw [C6.three_pow_mul_mesh] at h2
    have h3 : (0 : ℝ) ≤ (x.idx ⟨j, h⟩ : ℕ) * mesh k := by positivity
    constructor <;> linarith [h'.1, h'.2]

/-! ## The face -/

/-- The surface measure of the face of `faceCube x` that is the square of `x`. -/
@[expose] noncomputable def face (x : Terminal d k) : Measure (Vec d) :=
  BoxPoincare.boxFace (faceCube x).toBox x.dir x.positive

theorem face_eq (x : Terminal d k) :
    face x = (faceCube x).toBox.faceMeasure x.dir (x.sign / 2) := by
  unfold face BoxPoincare.boxFace
  congr 1
  cases h : x.positive <;> simp [Cube.toBox, faceCube, Terminal.sign, h] <;> ring

instance (x : Terminal d k) : IsFiniteMeasure (face x) :=
  BoxPoincare.isFiniteMeasure_boxFace _ _ _

theorem face_le_surface (x : Terminal d k) : face x ≤ (cell d).toBox.surface := by
  refine le_trans ?_ (BoxPoincare.boxFace_le_surface (cell d).toBox x.dir x.positive)
  have h : BoxPoincare.boxFace (cell d).toBox x.dir x.positive =
      (cell d).toBox.faceMeasure x.dir (x.sign / 2) := by
    unfold BoxPoincare.boxFace
    congr 1
    cases h : x.positive <;> norm_num [cell_lo, cell_hi, Terminal.sign, h]
  rw [face_eq, h]
  refine Measure.map_mono (Measure.restrict_mono_set volume ?_) (measurable_facePoint _ _)
  intro y hy j _
  have h1 := hy j trivial
  have hm := C6.mesh_pos k
  have hp : x.point j.1 = -(1 / 2) + ((x.idx j : ℕ) + 1 / 2) * mesh k := by
    simp [Terminal.point, j.2]
  simp only [Cube.toBox, faceCube, ite_eq_right j.2, mem_Ioo, hp] at h1
  have h3 : ((x.idx j : ℕ) : ℝ) + 1 ≤ 3 ^ k := by exact_mod_cast (x.idx j).2
  have h4 := mul_le_mul_of_nonneg_right h3 hm.le
  rw [C6.three_pow_mul_mesh] at h4
  have h5 : (0 : ℝ) ≤ (x.idx j : ℕ) * mesh k := by positivity
  change (cell d).toBox.lo j.1 < y j ∧ y j < (cell d).toBox.hi j.1
  rw [cell_lo, cell_hi]
  constructor <;> linarith [h1.1, h1.2]

theorem square_measurableSet (x : Terminal d k) : MeasurableSet ((cell d).square x) :=
  C6.square_measurableSet CellContacts.proof 0 x

theorem face_ae_mem_square (x : Terminal d k) : ∀ᵐ y ∂face x, y ∈ (cell d).square x := by
  rw [face_eq, Box.faceMeasure,
    ae_map_iff (measurable_facePoint _ _).aemeasurable
      (show MeasurableSet {y | y ∈ (cell d).square x} from square_measurableSet x)]
  have hm : MeasurableSet ((faceCube x).toBox.faceBase x.dir) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem hm] with y hy
  refine (C6.mem_square_iff 0 x _).2 ?_
  change _ ∧ ∀ j ≠ x.dir, |_ - (cell d).position x j| < _
  change facePoint _ _ _ _ = (cell d).position x x.dir ∧ _
  rw [position_eq]
  refine ⟨by simp [facePoint, Terminal.point], fun j hj => ?_⟩
  have h1 := hy ⟨j, hj⟩ trivial
  simp only [Cube.toBox, faceCube, ite_eq_right hj, mem_Ioo] at h1
  have h2 : facePoint x.dir (x.sign / 2) y j = y ⟨j, hj⟩ := by simp [facePoint, hj]
  rw [h2, abs_sub_lt_iff]
  constructor <;> linarith [h1.1, h1.2]

theorem surface_real_square (x : Terminal d k) :
    (cell d).toBox.surface.real ((cell d).square x) = mesh k ^ (d - 1) := by
  have h := (CellContacts.proof d (cell d) one_pos k 1 one_pos).2 x
  rw [h]
  simp [contactArea, cell, unitCell]

theorem face_real_univ (x : Terminal d k) : (face x).real Set.univ = mesh k ^ (d - 1) :=
  BoxPoincare.boxFace_real_univ (faceCube x) (C6.mesh_pos k).le _ _

/-- On the square of `x` the surface measure of the cell is that of the face. -/
theorem restrict_square (x : Terminal d k) :
    (cell d).toBox.surface.restrict ((cell d).square x) = face x := by
  have h1 : face x ≤ (cell d).toBox.surface.restrict ((cell d).square x) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (face_ae_mem_square x)]
    exact Measure.restrict_mono le_rfl (face_le_surface x)
  refine (Measure.eq_of_le_of_measure_univ_eq h1 ?_).symm
  rw [Measure.restrict_apply_univ,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (face_real_univ x).trans (surface_real_square x).symm

/-! ## The cubes near the boundary -/

/-- The points within `e` of the boundary of the cell. -/
@[expose] def layer (d k : ℕ) : Set (Vec d) := {y | ∃ i, 1 / 2 - mesh k < |y i|}

theorem measurableSet_layer : MeasurableSet (layer d k) := by
  have h : layer d k = ⋃ i, {y : Vec d | 1 / 2 - mesh k < |y i|} := by
    ext y
    simp [layer]
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))

/-- A point lies in at most one cube of each face. -/
theorem card_faceCube_le (y : Vec d)
    [DecidablePred fun x : Terminal d k => y ∈ (faceCube x).toSet] :
    (Finset.univ.filter fun x : Terminal d k => y ∈ (faceCube x).toSet).card ≤ 2 * d := by
  have h := Finset.card_le_card_of_injOn (fun x : Terminal d k => (x.dir, x.positive))
    (t := Finset.univ) (s := Finset.univ.filter fun x : Terminal d k => y ∈ (faceCube x).toSet)
    (fun _ _ => Finset.mem_univ _) (by
      rintro ⟨i, s, n⟩ hx ⟨i', s', n'⟩ hx' he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hx hx'
      congr 1
      funext j
      have h1 := faceCube_mem_other hx j.2
      have h2 := faceCube_mem_other hx' j.2
      have hm := C6.mesh_pos k
      have key : ∀ a b : ℕ, -(1 / 2) + (a : ℝ) * mesh k < y j →
          y j < -(1 / 2) + ((b : ℝ) + 1) * mesh k → a ≤ b := by
        intro a b ha hb
        have : (a : ℝ) * mesh k < ((b : ℝ) + 1) * mesh k := by linarith
        have : (a : ℝ) < (b : ℝ) + 1 := lt_of_mul_lt_mul_right this hm.le
        exact Nat.lt_add_one_iff.1 (by exact_mod_cast this)
      exact Fin.ext (le_antisymm (key _ _ h1.1 h2.2) (key _ _ h2.1 h1.2)))
  simpa [Fintype.card_prod, mul_comm] using h

theorem sum_integral_faceCube_le {f : Vec d → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hf : IntegrableOn f (cell d).toBox.toSet) :
    ∑ x : Terminal d k, ∫ y in (faceCube x).toSet, f y ≤
      (2 * d : ℕ) * ∫ y in (cell d).toBox.toSet, (layer d k).indicator f y := by
  have e : ∀ x : Terminal d k, ∫ y in (faceCube x).toSet, f y =
      ∫ y in (cell d).toBox.toSet, (faceCube x).toSet.indicator f y := fun x => by
    rw [setIntegral_indicator (faceCube x).measurableSet,
      inter_eq_self_of_subset_right (faceCube_subset x)]
  simp only [e]
  have hi : ∀ x : Terminal d k,
      IntegrableOn ((faceCube x).toSet.indicator f) (cell d).toBox.toSet := fun x =>
    hf.indicator (faceCube x).measurableSet
  rw [← integral_finsetSum _ fun x _ => hi x, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun x _ => hi x)
    ((hf.indicator measurableSet_layer).const_mul _) fun y => ?_
  classical
  have h1 : ∀ x : Terminal d k, (faceCube x).toSet.indicator f y =
      if y ∈ (faceCube x).toSet then (layer d k).indicator f y else 0 := fun x => by
    by_cases h : y ∈ (faceCube x).toSet
    · rw [ite_eq_left h, indicator_of_mem h,
        indicator_of_mem (show y ∈ layer d k from ⟨_, (faceCube_mem_dir h).1⟩)]
    · rw [ite_eq_right h, indicator_of_notMem h]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_faceCube_le y)
    (indicator_nonneg (fun _ _ => hf0 _) _)

theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := by
  have e : mesh = fun k => (3 : ℝ)⁻¹ ^ k := funext C6.mesh_eq_pow
  rw [e]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem tendsto_integral_layer {f : Vec d → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hf : IntegrableOn f (cell d).toBox.toSet) :
    Tendsto (fun k => ∫ y in (cell d).toBox.toSet, (layer d k).indicator f y) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (cell d).toBox.toSet)
    (F := fun k y => (layer d k).indicator f y) (f := fun _ => 0) f
    (fun k => (hf.indicator measurableSet_layer).aestronglyMeasurable) hf
    (fun k => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => hf0 _) _)]
      exact indicator_le_self' (fun _ _ => hf0 _) _)
    ((ae_restrict_mem (cell d).toBox.measurableSet_toSet).mono fun y hy => by
      have h : ∀ᶠ k in atTop, y ∉ layer d k := by
        have h : ∀ᶠ k in atTop, ∀ i, mesh k < 1 / 2 - |y i| := by
          refine eventually_all.2 fun i => tendsto_mesh.eventually_lt_const ?_
          have h1 := hy i
          rw [cell_lo, cell_hi] at h1
          exact sub_pos.2 (abs_lt.2 h1)
        refine h.mono fun k hk ⟨i, hi⟩ => ?_
        linarith [hk i]
      exact tendsto_const_nhds.congr' (h.mono fun k hk => (indicator_of_notMem hk f).symm))
  simpa using h

end HDHC.CellB.ContactRefinement
