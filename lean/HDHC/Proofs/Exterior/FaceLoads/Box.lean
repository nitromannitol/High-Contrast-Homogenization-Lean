module

public import HDHC.Defs.Cube.Basic
public import HDHC.Proofs.Compact.PatchGeometry
public import HDHC.Proofs.Compact.GoodPatches.Counting
public import HDHC.Proofs.Compact.LocalMeasurement.Load

/-!
# The closed cube of a list of cells, its collars, and volumes of patches

Helper of `FaceLoads.Stmt`: the cube `Q`, the points within `w` of its boundary, the number of cells
near the boundary, and the sum of the volumes of patches inside a set.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X3

noncomputable section

variable {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ}

/-- The distance of `y` to a face of the cube of `L^d` cells, negative outside. -/
def faceCoord (z₀ : Fin d → ℤ) (L : ℕ) (y : Vec d) (p : Fin d × Bool) : ℝ :=
  if p.2 then y p.1 - (z₀ p.1 - 1 / 2) else z₀ p.1 + L - 1 / 2 - y p.1

/-- The points of the cube at distance at least `a` from the boundary. -/
def innerBox (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ) : Set (Vec d) := {y | ∀ p, a ≤ faceCoord z₀ L y p}

/-- The points at distance at most `w` from a face. -/
def collar (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) : Set (Vec d) := {y | ∃ p, faceCoord z₀ L y p ≤ w}

theorem continuous_faceCoord (p : Fin d × Bool) : Continuous fun y => faceCoord z₀ L y p := by
  unfold faceCoord
  split <;> fun_prop

theorem innerBox_mono {a a' : ℝ} (h : a ≤ a') : innerBox z₀ L a' ⊆ innerBox z₀ L a :=
  fun _ hy p => h.trans (hy p)

theorem isClosed_innerBox (a : ℝ) : IsClosed (innerBox z₀ L a) := by
  have h : innerBox z₀ L a = ⋂ p, {y | a ≤ faceCoord z₀ L y p} := by
    ext y
    simp only [innerBox, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_faceCoord p)

theorem isClosed_collar (w : ℝ) : IsClosed (collar z₀ L w) := by
  have h : collar z₀ L w = ⋃ p, {y | faceCoord z₀ L y p ≤ w} := by
    ext y
    simp only [collar, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iUnion_of_finite fun p => isClosed_le (continuous_faceCoord p) continuous_const

theorem mem_innerBox_iff {a : ℝ} {y : Vec d} : y ∈ innerBox z₀ L a ↔
    ∀ i, (z₀ i : ℝ) - 1 / 2 + a ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 - a := by
  constructor
  · intro h i
    have h1 := h (i, true)
    have h2 := h (i, false)
    simp only [faceCoord, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro h ⟨i, b⟩
    obtain ⟨h1, h2⟩ := h i
    cases b <;> simp only [faceCoord, ite_true, Bool.false_eq_true, ite_false] <;> linarith

theorem isCompact_innerBox_inter_collar {a : ℝ} (w : ℝ) :
    IsCompact (innerBox z₀ L a ∩ collar z₀ L w) := by
  have h : IsCompact (Set.Icc (fun i => (z₀ i : ℝ) - 1 / 2 + a) fun i => z₀ i + L - 1 / 2 - a) :=
    isCompact_Icc
  refine h.of_isClosed_subset ((isClosed_innerBox a).inter (isClosed_collar w)) fun y hy => ?_
  have h1 := mem_innerBox_iff.1 hy.1
  exact ⟨fun i => (h1 i).1, fun i => (h1 i).2⟩

/-- The integer points of the cube are the cells of the cube. -/
theorem intVec_mem_innerBox_iff {z : Fin d → ℤ} :
    intVec z ∈ innerBox z₀ L 0 ↔ z ∈ cubeCells z₀ L := by
  rw [mem_innerBox_iff]
  simp only [cubeCells, Fintype.mem_piFinset, Finset.mem_Ico, intVec, add_zero]
  refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h3 : (z₀ i : ℝ) < z i + 1 := by linarith
    have h4 : (z i : ℝ) < z₀ i + L := by linarith
    norm_cast at h3 h4
    omega
  · have h3 : (z₀ i : ℝ) ≤ z i := by exact_mod_cast h1
    have h4 : (z i : ℝ) + 1 ≤ z₀ i + L := by
      have : z i + 1 ≤ z₀ i + L := by omega
      exact_mod_cast this
    exact ⟨by linarith, by linarith⟩

/-- The volume of the points of the cube within `w` of the boundary. -/
theorem volume_collar_le (hL : 1 ≤ L) {w : ℝ} (hw : 0 ≤ w) :
    volume (innerBox z₀ L 0 ∩ collar z₀ L w) ≤
      ENNReal.ofReal (2 * d * w * (L : ℝ) ^ (d - 1)) := by
  classical
  let lo : Fin d × Bool → Vec d := fun p i =>
    if i = p.1 then (if p.2 then z₀ i - 1 / 2 else z₀ i + L - 1 / 2 - w) else z₀ i - 1 / 2
  let hi : Fin d × Bool → Vec d := fun p i =>
    if i = p.1 then (if p.2 then z₀ i - 1 / 2 + w else z₀ i + L - 1 / 2) else z₀ i + L - 1 / 2
  have hsub : innerBox z₀ L 0 ∩ collar z₀ L w ⊆ ⋃ p, Set.Icc (lo p) (hi p) := by
    rintro y ⟨hy, p, hp⟩
    have h1 := mem_innerBox_iff.1 hy
    refine Set.mem_iUnion.2 ⟨p, fun i => ?_, fun i => ?_⟩
    all_goals
      have h2 := h1 i
      simp only [lo, hi]
      split
      next hip =>
        subst hip
        obtain ⟨j, b⟩ := p
        cases b <;> simp only [faceCoord, ite_true, Bool.false_eq_true, ite_false] at hp h2 ⊢ <;>
          linarith
      next => linarith
  have hvol : ∀ p, volume (Set.Icc (lo p) (hi p)) = ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) := by
    intro p
    have h1 : ∀ i, hi p i - lo p i = if i = p.1 then w else (L : ℝ) := by
      intro i
      simp only [lo, hi]
      split
      · split <;> ring
      · ring
    rw [Real.volume_Icc_pi]
    simp only [h1]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by split <;> positivity]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1), ite_eq_left rfl]
    congr 1
    rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le volume _).trans (le_of_eq ?_))
  simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

/-- The number of cells of the cube within `w` of the boundary. -/
theorem card_collar_le (hL : 1 ≤ L) {w : ℝ} (hw : 0 ≤ w) (T : Finset (Fin d → ℤ))
    (hT : ∀ z ∈ T, z ∈ cubeCells z₀ L ∧ intVec z ∈ collar z₀ L w) :
    (T.card : ℝ) ≤ 2 * d * (w + 1 / 2) * (L : ℝ) ^ (d - 1) := by
  have h1 := TrialLoad.tsum_one_le_volume (d := d) (T : Set (Fin d → ℤ))
    (D := innerBox z₀ L 0 ∩ collar z₀ L (w + 1 / 2)) fun z hz y hy => by
      obtain ⟨h2, p, h3⟩ := hT z hz
      have h4 := mem_innerBox_iff.1 (intVec_mem_innerBox_iff.2 h2)
      refine ⟨mem_innerBox_iff.2 fun i => ?_, p, ?_⟩
      · have h5 := abs_le.1 (hy i)
        have h6 : z ∈ cubeCells z₀ L := h2
        simp only [cubeCells, Fintype.mem_piFinset, Finset.mem_Ico] at h6
        obtain ⟨h7, h8⟩ := h6 i
        have h9 : (z₀ i : ℝ) ≤ z i := by exact_mod_cast h7
        have h10 : (z i : ℝ) + 1 ≤ z₀ i + L := by
          have : z i + 1 ≤ z₀ i + L := by omega
          exact_mod_cast this
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨i, b⟩ := p
        have h5 := abs_le.1 (hy i)
        cases b <;> simp only [faceCoord, intVec, ite_true, Bool.false_eq_true,
          ite_false] at h3 ⊢ <;> linarith
  rw [Finset.tsum_subtype' T fun _ => (1 : ℝ≥0∞)] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := h1.trans (volume_collar_le hL (by linarith : (0 : ℝ) ≤ w + 1 / 2))
  rw [← ENNReal.ofReal_natCast] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- Patches that lie in `E` have total volume at most a constant times the volume of `E`, since a
point lies in boundedly many patches. -/
theorem exists_sum_volume_patch_le (hd : 1 ≤ d) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ (Lm : Mat d), Lm.det ≠ 0 → ∀ (E : Set (Vec d)), MeasurableSet E →
      ∀ T : Finset (Fin d → ℤ), (∀ k ∈ T, patch Lm k ⊆ E) →
        ∑ k ∈ T, volume (patch Lm k) ≤ ENNReal.ofReal N * volume E := by
  classical
  have hϱ := CompactK5.patchMesh_pos hd
  refine ⟨(2 * 2 / patchMesh d + 1) ^ d, by positivity, fun Lm hdet E hE T hT => ?_⟩
  have hm : ∀ k, MeasurableSet (patch Lm k) := fun k =>
    (K11.isOpen_patch (isUnit_iff_ne_zero.2 hdet) k).measurableSet
  have h1 : ∀ y, ∑ k ∈ T, (patch Lm k).indicator (fun _ => (1 : ℝ≥0∞)) y ≤
      E.indicator (fun _ => ENNReal.ofReal ((2 * 2 / patchMesh d + 1) ^ d)) y := by
    intro y
    have h2 : ∑ k ∈ T, (patch Lm k).indicator (fun _ => (1 : ℝ≥0∞)) y =
        ((T.filter fun k => y ∈ patch Lm k).card : ℝ≥0∞) := by
      simp only [Set.indicator_apply]
      exact Finset.sum_boole _ _
    rw [h2]
    by_cases hy : y ∈ E
    swap
    · rw [Set.indicator_of_notMem hy, Finset.filter_eq_empty_iff.2 fun k hk h => hy (hT k hk h)]
      simp
    rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨I, hI, hIc⟩ := CompactK5.exists_finset_lattice hϱ (zero_le_two (α := ℝ)) (Lm⁻¹ *ᵥ y)
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun k hk => hI k fun i => ?_)) hIc
    have h3 := (Finset.mem_filter.1 hk).2
    rw [patch, CompactK2.mem_ellipsoid_smul_iff hdet two_pos, mulVec_sub,
      CompactK5.inv_mulVec_patchCenter hdet] at h3
    have h4 := (CompactK2.abs_apply_le_eLen _ i).trans h3.le
    rw [Pi.sub_apply, abs_sub_comm] at h4
    exact h4
  have h5 := lintegral_mono (μ := volume) h1
  rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hm k),
    lintegral_indicator_const hE] at h5
  simpa only [lintegral_indicator_const (hm _), one_mul] using h5

end

end HDHC.X3
