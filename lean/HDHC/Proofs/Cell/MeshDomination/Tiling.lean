module

public import HDHC.Defs.Cube.Basic
public import HDHC.Proofs.Cell.MeshDomination.Faces
public import HDHC.Proofs.Foundation.ResponsePartition

/-!
# The unit cells of a cube

Helpers for `MeshDomination.Stmt`, `MeshLimit.Stmt` and `MeshLimitMean.Stmt`: the integral over the
cube is the sum of the integrals over its cells, and the position of the squares of the cells in the
closed cube.
-/

public section

open MeasureTheory

namespace HDHC.MeshDomination

variable {d n : ℕ}

theorem mem_cubeCells {o : Fin d → ℤ} {L : ℕ} {z : Fin d → ℤ} :
    z ∈ cubeCells o L ↔ ∀ i, o i ≤ z i ∧ z i < o i + L := by
  simp only [cubeCells, Fintype.mem_piFinset, Finset.mem_Ico]

theorem card_cubeCells (o : Fin d → ℤ) (L : ℕ) : (cubeCells o L).card = L ^ d := by
  simp [cubeCells]

theorem cubeCells_nonempty (o : Fin d → ℤ) {L : ℕ} (hL : 0 < L) : (cubeCells o L).Nonempty := by
  rw [← Finset.card_pos, card_cubeCells]
  exact pow_pos hL d

theorem unitCell_subset_cube {o : Fin d → ℤ} {L : ℕ} {z : Fin d → ℤ} (hz : z ∈ cubeCells o L) :
    (unitCell z).toSet ⊆ (cubeOfCells o L).toSet := by
  refine ResponsePartition.toSet_subset fun i => ?_
  have h := mem_cubeCells.1 hz i
  have h1 : (o i : ℝ) ≤ z i := by exact_mod_cast h.1
  have h2 : (z i : ℝ) + 1 ≤ o i + L := by exact_mod_cast h.2
  change |(z i : ℝ) - ((o i : ℝ) + ((L : ℝ) - 1) / 2)| + 1 / 2 ≤ (L : ℝ) / 2
  have h3 : |(z i : ℝ) - ((o i : ℝ) + ((L : ℝ) - 1) / 2)| ≤ ((L : ℝ) - 1) / 2 := by
    rw [abs_le]; constructor <;> linarith
  linarith

theorem disjoint_unitCell {z w : Fin d → ℤ} (h : z ≠ w) :
    Disjoint (unitCell z).toSet (unitCell w).toSet := by
  refine ResponsePartition.toSet_disjoint ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨i, ?_⟩
  have h1 : (1 : ℤ) ≤ |z i - w i| := Int.one_le_abs (sub_ne_zero.2 hi)
  have h2 : (1 : ℝ) ≤ |(z i : ℝ) - w i| := by exact_mod_cast h1
  change ((1 : ℝ) + 1) / 2 ≤ |(z i : ℝ) - w i|
  linarith

/-- The integral over a cube of integer side is the sum of the integrals over its cells. -/
theorem sum_setIntegral_unitCell (o : Fin d → ℤ) (L : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cubeOfCells o L).toSet) :
    ∑ z ∈ cubeCells o L, ∫ x in (unitCell z).toSet, f x =
      ∫ x in (cubeOfCells o L).toSet, f x := by
  set F := cubeCells o L with hF
  set R : F → Set (Vec d) := fun z => (unitCell z.1).toSet with hR
  have hsub : ∀ z, R z ⊆ (cubeOfCells o L).toSet := fun z => unitCell_subset_cube z.2
  have hdisj : Pairwise (Function.onFun Disjoint R) := fun z w h =>
    disjoint_unitCell fun h' => h (Subtype.ext h')
  have hmeas : ∀ z, MeasurableSet (R z) := fun z => (unitCell z.1).measurableSet
  have hvol : volume (⋃ z, R z) = volume (cubeOfCells o L).toSet := by
    rw [measure_iUnion hdisj hmeas, tsum_fintype, (cubeOfCells o L).volume_toSet]
    have h1 : ∀ z, volume (R z) = 1 := fun z => by
      rw [hR]
      dsimp only
      rw [(unitCell z.1).volume_toSet]
      simp [unitCell]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hF, card_cubeCells,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    change (L : ENNReal) ^ d = ENNReal.ofReal (L : ℝ) ^ d
    rw [ENNReal.ofReal_natCast]
  have hae : (⋃ z, R z : Set (Vec d)) =ᵐ[volume] (cubeOfCells o L).toSet := by
    refine ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 (Set.iUnion_subset hsub), measure_empty], ?_⟩
    rw [measure_sdiff (Set.iUnion_subset hsub)
      (MeasurableSet.iUnion hmeas).nullMeasurableSet
      (hvol ▸ (cubeOfCells o L).volume_ne_top), hvol, tsub_self]
  rw [← setIntegral_congr_set hae,
    integral_iUnion_fintype hmeas hdisj fun z => hf.mono_set (hsub z)]
  exact (Finset.sum_coe_sort F fun z => ∫ x in (unitCell z).toSet, f x).symm

/-- The squares of the cells lie in the closed cube. -/
theorem square_subset_closed {o : Fin d → ℤ} {L : ℕ} {z : Fin d → ℤ} (hz : z ∈ cubeCells o L)
    (x : Terminal d n) : (unitCell z).square x ⊆ (cubeOfCells o L).toBox.closedSet := by
  intro y hy i
  change (o i : ℝ) + ((L : ℝ) - 1) / 2 - (L : ℝ) / 2 ≤ y i ∧
    y i ≤ (o i : ℝ) + ((L : ℝ) - 1) / 2 + (L : ℝ) / 2
  have h := mem_cubeCells.1 hz i
  have h1 : (o i : ℝ) ≤ z i := by exact_mod_cast h.1
  have h2 : (z i : ℝ) + 1 ≤ o i + L := by exact_mod_cast h.2
  have h3 : (z i : ℝ) - 1 / 2 ≤ y i ∧ y i ≤ z i + 1 / 2 := by
    rw [mem_square_iff] at hy
    by_cases hi : i = x.dir
    · subst hi
      have h4 := hy.1
      rw [point_dir] at h4
      change y x.dir = (z x.dir : ℝ) + x.sign / 2 at h4
      unfold Terminal.sign at h4
      cases hp : x.positive <;> rw [hp] at h4 <;> norm_num at h4 <;> constructor <;> linarith
    · have h4 := abs_sub_lt_iff.1 (hy.2 i hi)
      have h5 := point_bounds x hi
      change y i - ((z i : ℝ) + x.point i) < _ ∧ ((z i : ℝ) + x.point i) - y i < _ at h4
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  constructor <;> linarith [h3.1, h3.2]

/-- The square of a terminal whose neighbor is outside the cube lies on the boundary of the
cube. -/
theorem notMem_cube_of_exterior {o : Fin d → ℤ} {L : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ cubeCells o L) {x : Terminal d n} (hx : z + x.step ∉ cubeCells o L) {y : Vec d}
    (hy : y ∈ (unitCell z).square x) : y ∉ (cubeOfCells o L).toSet := by
  intro hmem
  have h1 := hmem x.dir
  change (o x.dir : ℝ) + ((L : ℝ) - 1) / 2 - (L : ℝ) / 2 < y x.dir ∧
    y x.dir < (o x.dir : ℝ) + ((L : ℝ) - 1) / 2 + (L : ℝ) / 2 at h1
  have h2 := ((mem_square_iff z x y).1 hy).1
  rw [point_dir] at h2
  change y x.dir = (z x.dir : ℝ) + x.sign / 2 at h2
  refine hx (mem_cubeCells.2 fun i => ?_)
  have h3 := mem_cubeCells.1 hz i
  by_cases hi : i = x.dir
  · subst hi
    unfold Terminal.sign at h2
    simp only [Terminal.step, Pi.add_apply, Pi.single_eq_same]
    cases hp : x.positive <;> rw [hp] at h2 <;> norm_num at h2 ⊢
    · have h4 : (o x.dir : ℝ) < z x.dir := by linarith [h1.1]
      have h5 : o x.dir < z x.dir := by exact_mod_cast h4
      omega
    · have h4 : (z x.dir : ℝ) + 1 < o x.dir + L := by linarith [h1.2]
      have h5 : z x.dir + 1 < o x.dir + L := by exact_mod_cast h4
      omega
  · simpa only [Terminal.step, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] using h3

end HDHC.MeshDomination
