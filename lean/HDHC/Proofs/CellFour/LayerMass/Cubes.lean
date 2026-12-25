module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Cell.BoxPoincare.Cube
public import HDHC.Proofs.Cell.BoxPoincare.Grid

/-!
# The grid of cubes of side `3^{-k}` in the cell at the origin

Helper file of `HDHC.LayerMass.proof` ((3.15)): the triadic descendants of side `3^{-k}` are the
cubes of a grid, they fill the cell, and only those along the boundary meet the boundary layer of
width `3^{-k}`.
-/

@[expose] public section

open MeasureTheory Set

namespace HDHC

namespace CellC.LayerMass

variable {d : ℕ}

/-- The lower corner of the cell at the origin. -/
noncomputable def corner (d : ℕ) : Vec d := fun _ => -(1 / 2)

theorem cell_nondegenerate : (unitCell (0 : Fin d → ℤ)).toBox.IsNondegenerate :=
  BoxPoincare.cube_nondegenerate (by norm_num [unitCell])

/-- The multi-indices of the cubes of side `3^{-k}` of the cell. -/
def grid (d k : ℕ) : Finset (Fin d → ℕ) := BoxPoincare.gridIdx fun _ => 3 ^ k

/-- The cube of side `3^{-k}` with the multi-index `j`. -/
noncomputable def cube (k : ℕ) (j : Fin d → ℕ) : Cube d :=
  BoxPoincare.gridCube (corner d) (mesh k) j

theorem mem_grid {k : ℕ} {j : Fin d → ℕ} : j ∈ grid d k ↔ ∀ i, j i < 3 ^ k :=
  BoxPoincare.mem_gridIdx

theorem cube_side (k : ℕ) (j : Fin d → ℕ) : (cube k j).side = mesh k := rfl

theorem mesh_mul_pow (k : ℕ) : mesh k * 3 ^ k = 1 := by
  unfold mesh; exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))

theorem mesh_succ (k : ℕ) : mesh (k + 1) = mesh k / 3 := by
  unfold mesh; rw [pow_succ]; field_simp

theorem mesh_injective : Function.Injective mesh := fun a b h => by
  unfold mesh at h
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num) (inv_injective h)

theorem cube_third (k : ℕ) (j : Fin d → ℕ) (e : Fin d → Fin 3) :
    (cube k j).third e = cube (k + 1) (fun i => 3 * j i + (e i : ℕ)) := by
  simp only [cube, BoxPoincare.gridCube, Cube.third, corner, mesh_succ]
  congr 1
  funext i
  push_cast
  ring

theorem unitCell_eq : (unitCell (0 : Fin d → ℤ)) = cube 0 0 := by
  simp only [unitCell, cube, BoxPoincare.gridCube, corner, mesh, pow_zero, inv_one]
  congr 1
  funext i
  simp [intVec]

theorem isDesc_cube (k : ℕ) :
    ∀ j ∈ grid d k, IsTriadicDescendant (unitCell 0) (cube k j) := by
  induction k with
  | zero =>
    intro j hj
    have h0 : j = 0 := funext fun i => by
      have := mem_grid.1 hj i
      simpa using this
    rw [h0, ← unitCell_eq]
    exact .refl
  | succ k ih =>
    intro j hj
    have hq : (fun i => j i / 3) ∈ grid d k := mem_grid.2 fun i => by
      have := mem_grid.1 hj i
      rw [pow_succ] at this
      omega
    have h := IsTriadicDescendant.third (ih _ hq) fun i => ⟨j i % 3, Nat.mod_lt _ (by norm_num)⟩
    rw [cube_third] at h
    have e : (fun i => 3 * (j i / 3) + j i % 3) = j := funext fun i => Nat.div_add_mod _ _
    dsimp only at h
    rwa [e] at h

theorem exists_cube {D : Cube d} (h : IsTriadicDescendant (unitCell 0) D) :
    ∃ k, ∃ j ∈ grid d k, D = cube k j := by
  induction h with
  | refl => exact ⟨0, 0, mem_grid.2 fun i => by simp, unitCell_eq⟩
  | third _ e ih =>
    obtain ⟨k, j, hj, rfl⟩ := ih
    refine ⟨k + 1, _, mem_grid.2 fun i => ?_, cube_third k j e⟩
    have h1 := mem_grid.1 hj i
    have h2 := (e i).isLt
    rw [pow_succ]
    omega

theorem desc_of_side {D : Cube d} (h : IsTriadicDescendant (unitCell 0) D) {k : ℕ}
    (hs : D.side = mesh k) : ∃ j ∈ grid d k, D = cube k j := by
  obtain ⟨k', j, hj, rfl⟩ := exists_cube h
  obtain rfl : k' = k := mesh_injective hs
  exact ⟨j, hj, rfl⟩

theorem gridBox_eq (k : ℕ) :
    BoxPoincare.gridBox (corner d) (mesh k) (fun _ => 3 ^ k) =
      (unitCell (0 : Fin d → ℤ)).toBox := by
  simp only [BoxPoincare.gridBox, Cube.toBox, unitCell, corner]
  congr 1
  · funext i
    simp [intVec, corner]
  · funext i
    have h := mesh_mul_pow k
    simp only [intVec, Pi.zero_apply, Int.cast_zero]
    push_cast
    linear_combination h

theorem cube_subset {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ grid d k) :
    (cube k j).toSet ⊆ (unitCell (0 : Fin d → ℤ)).toSet := by
  have h := BoxPoincare.gridCube_subset (c := corner d) (mesh_pos k) hj
  rw [gridBox_eq] at h
  exact h

theorem integral_cell {k : ℕ} {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet) :
    ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, f x =
      ∑ j ∈ grid d k, ∫ x in (cube k j).toSet, f x := by
  have h := BoxPoincare.setIntegral_gridBox (c := corner d) (mesh_pos k) (fun _ => 3 ^ k) (f := f)
  rw [gridBox_eq] at h
  exact h hf

/-! ## The cubes along the boundary -/

/-- The multi-indices of the cubes with a face in the boundary of the cell. -/
def bdry (d k : ℕ) : Finset (Fin d → ℕ) :=
  (grid d k).filter fun j => ∃ i, j i = 0 ∨ j i = 3 ^ k - 1

theorem mem_bdry_of_layer {k : ℕ} {j : Fin d → ℕ} {x : Vec d} (hj : j ∈ grid d k)
    (hx : x ∈ (cube k j).toSet) (hl : x ∈ boundaryLayer d (mesh k)) : j ∈ bdry d k := by
  refine Finset.mem_filter.2 ⟨hj, ?_⟩
  obtain ⟨-, i, hi⟩ := hl
  refine ⟨i, ?_⟩
  rw [← Cube.toBox_toSet] at hx
  have h1 := hx i
  rw [cube, BoxPoincare.gridCube_lo, BoxPoincare.gridCube_hi] at h1
  simp only [corner] at h1
  have ht := mesh_pos k
  have h3 := mesh_mul_pow k
  have h4 : 1 / 2 - mesh k ≤ |x i| := by linarith
  rcases le_abs.1 h4 with h | h
  · right
    have h5 : mesh k * 3 ^ k < mesh k * ((j i : ℝ) + 2) := by
      rw [h3]; nlinarith [h1.2]
    have h6 : (3 : ℝ) ^ k < (j i : ℝ) + 2 := lt_of_mul_lt_mul_left h5 ht.le
    have h7 : 3 ^ k < j i + 2 := by exact_mod_cast h6
    have h8 := mem_grid.1 hj i
    omega
  · left
    have h5 : mesh k * (j i : ℝ) < mesh k * 1 := by nlinarith [h1.1]
    have h6 : (j i : ℝ) < 1 := lt_of_mul_lt_mul_left h5 ht.le
    have h7 : j i < 1 := by exact_mod_cast h6
    omega

theorem measurableSet_layer (t : ℝ) : MeasurableSet (boundaryLayer d t) := by
  have e : boundaryLayer d t =
      (unitCell (0 : Fin d → ℤ)).toSet ∩ ⋃ i, {x : Vec d | 1 / 2 - |x i| ≤ t} := by
    ext x
    simp [boundaryLayer]
  rw [e]
  refine (unitCell (0 : Fin d → ℤ)).toBox.measurableSet_toSet.inter
    (MeasurableSet.iUnion fun i => ?_)
  exact measurableSet_le (by fun_prop) measurable_const

theorem layer_subset (t : ℝ) : boundaryLayer d t ⊆ (unitCell (0 : Fin d → ℤ)).toSet :=
  fun _ hx => hx.1

/-- The integral over the layer is at most the sum over the cubes along the boundary. -/
theorem integral_layer_le {k : ℕ} {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x in boundaryLayer d (mesh k), f x ≤ ∑ j ∈ bdry d k, ∫ x in (cube k j).toSet, f x := by
  set L := boundaryLayer d (mesh k) with hL
  have hLm : MeasurableSet L := measurableSet_layer _
  have e1 : ∫ x in L, f x = ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, L.indicator f x := by
    rw [setIntegral_indicator hLm, inter_eq_self_of_subset_right (layer_subset _)]
  rw [e1, integral_cell (k := k) (hf.indicator hLm),
    ← Finset.sum_filter_add_sum_filter_not (grid d k) (fun j => ∃ i, j i = 0 ∨ j i = 3 ^ k - 1)]
  have h2 : ∑ j ∈ (grid d k).filter (fun j => ¬∃ i, j i = 0 ∨ j i = 3 ^ k - 1),
      ∫ x in (cube k j).toSet, L.indicator f x = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hg, hn⟩ := Finset.mem_filter.1 hj
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    refine indicator_of_notMem (fun hxL => hn ?_) f
    exact (Finset.mem_filter.1 (mem_bdry_of_layer hg hx hxL)).2
  rw [h2, add_zero]
  refine Finset.sum_le_sum fun j hj => ?_
  have hi : IntegrableOn f (cube k j).toSet := hf.mono_set (cube_subset (Finset.mem_filter.1 hj).1)
  refine integral_mono (hi.indicator hLm) hi fun x => ?_
  exact indicator_le_self' (fun y _ => h0 y) x

theorem exists_face {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ bdry d k) :
    ∃ p : Fin d × Bool, j ∈ BoxPoincare.slabIdx (fun _ => 3 ^ k) p.1 p.2 := by
  obtain ⟨hg, i, hi⟩ := Finset.mem_filter.1 hj
  have key : ∀ s : Bool, j i = (if s then 3 ^ k - 1 else 0) →
      j ∈ BoxPoincare.slabIdx (fun _ => 3 ^ k) i s := by
    intro s hs
    rw [BoxPoincare.slabIdx, Fintype.mem_piFinset]
    intro m
    by_cases hm : m = i
    · subst hm
      rw [ite_eq_left rfl, Finset.mem_singleton]
      exact hs
    · rw [ite_eq_right hm, Finset.mem_range]
      exact mem_grid.1 hg m
  rcases hi with h | h
  · exact ⟨(i, false), key false (by simpa using h)⟩
  · exact ⟨(i, true), key true (by simpa using h)⟩

/-- Faces of different cubes along the boundary of the cell are different parts of it. -/
theorem sum_face_le {k : ℕ} (F : (Fin d → ℕ) → Fin d × Bool)
    (hF : ∀ j ∈ bdry d k, j ∈ BoxPoincare.slabIdx (fun _ => 3 ^ k) (F j).1 (F j).2)
    {f : Vec d → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f (unitCell (0 : Fin d → ℤ)).toBox.surface) :
    ∑ j ∈ bdry d k, ∫ x, f x ∂BoxPoincare.boxFace (cube k j).toBox (F j).1 (F j).2 ≤
      ∫ x, f x ∂(unitCell (0 : Fin d → ℤ)).toBox.surface := by
  set Q := (unitCell (0 : Fin d → ℤ)).toBox with hQ
  have hface : ∀ p : Fin d × Bool, Integrable f (BoxPoincare.boxFace Q p.1 p.2) :=
    fun p => hf.mono_measure (BoxPoincare.boxFace_le_surface Q p.1 p.2)
  have hsplit : ∀ p : Fin d × Bool, ∫ x, f x ∂BoxPoincare.boxFace Q p.1 p.2 =
      ∑ j ∈ BoxPoincare.slabIdx (fun _ => 3 ^ k) p.1 p.2,
        ∫ x, f x ∂BoxPoincare.boxFace (cube k j).toBox p.1 p.2 := by
    intro p
    have h := BoxPoincare.integral_boxFace_gridBox (c := corner d) (mesh_pos k)
      (n := fun _ => 3 ^ k) (fun _ => Nat.one_le_pow _ _ (by norm_num)) p.1 p.2 (f := f)
    rw [gridBox_eq] at h
    exact h (hface p)
  have hR : ∫ x, f x ∂Q.surface = ∑ p : Fin d × Bool, ∫ x, f x ∂BoxPoincare.boxFace Q p.1 p.2 := by
    rw [BoxPoincare.surface_eq_sum_boxFace, Fintype.sum_prod_type,
      integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum_measure]
      exact fun s _ => hface (i, s)
    · exact fun i _ => integrable_finsetSum_measure.2 fun s _ => hface (i, s)
  rw [hR, ← Finset.sum_fiberwise_of_maps_to (g := F) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [hsplit p]
  have e : ∑ j ∈ (bdry d k).filter (fun j => F j = p),
        ∫ x, f x ∂BoxPoincare.boxFace (cube k j).toBox (F j).1 (F j).2 =
      ∑ j ∈ (bdry d k).filter (fun j => F j = p),
        ∫ x, f x ∂BoxPoincare.boxFace (cube k j).toBox p.1 p.2 :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
    fun _ _ _ => integral_nonneg h0
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  exact h2 ▸ hF j h1

theorem card_slab (k : ℕ) (i : Fin d) (s : Bool) :
    (BoxPoincare.slabIdx (fun _ => 3 ^ k) i s).card = (3 ^ k) ^ (d - 1) := by
  rw [BoxPoincare.slabIdx, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl,
    Finset.card_singleton, one_mul]
  rw [Finset.prod_congr rfl (g := fun _ => 3 ^ k) fun m hm => by
    rw [ite_eq_right (Finset.ne_of_mem_erase hm), Finset.card_range]]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

theorem card_bdry (k : ℕ) : (bdry d k).card ≤ 2 * d * (3 ^ k) ^ (d - 1) := by
  have h : bdry d k ⊆ (Finset.univ : Finset (Fin d × Bool)).biUnion
      fun p => BoxPoincare.slabIdx (fun _ => 3 ^ k) p.1 p.2 := fun j hj => by
    obtain ⟨p, hp⟩ := exists_face hj
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, hp⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  simp only [card_slab, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul]
  ring

/-- The layer of width `t` has volume at most `2 d t`. -/
theorem volume_layer_le (hd : 1 ≤ d) (k : ℕ) :
    ∫ _ in boundaryLayer d (mesh k), (1 : ℝ) ≤ 2 * d * mesh k := by
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (unitCell (0 : Fin d → ℤ)).toSet :=
    integrableOn_const (unitCell (0 : Fin d → ℤ)).toBox.volume_ne_top
  refine (integral_layer_le (k := k) hi fun _ => zero_le_one).trans ?_
  have hv : ∀ j : Fin d → ℕ, ∫ _ in (cube k j).toSet, (1 : ℝ) = mesh k ^ d := fun j => by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact BoxPoincare.volume_real_cube (Q := cube k j) (mesh_pos k)
  simp only [hv, Finset.sum_const, nsmul_eq_mul]
  have hc : ((bdry d k).card : ℝ) ≤ 2 * d * (3 ^ k) ^ (d - 1) := by
    exact_mod_cast card_bdry (d := d) k
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (mesh_pos k).le _)).trans (le_of_eq ?_)
  have e : mesh k ^ d = mesh k ^ (d - 1) * mesh k := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have h1 : ((3 : ℝ) ^ k) ^ (d - 1) * mesh k ^ (d - 1) = 1 := by
    rw [← mul_pow, mul_comm, mesh_mul_pow, one_pow]
  rw [e]
  linear_combination (2 * (d : ℝ) * mesh k) * h1

end CellC.LayerMass

end HDHC
