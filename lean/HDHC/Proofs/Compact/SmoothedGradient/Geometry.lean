module

public import HDHC.Proofs.Compact.SmoothedGradient.Cells
public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Volumes, lattice counts and overlaps for the smoothed gradient

Helpers for `SmoothedGradient.Stmt`: the volume of an ellipsoid, the cells and lattice points near a
point, and the overlap of the patches.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2

variable {d n : ℕ}

/-! ## The Euclidean length -/

theorem eLen_neg (v : Vec d) : eLen (-v) = eLen v := by
  simp only [eLen, WithLp.toLp_neg, norm_neg]

theorem eLen_smul (s : ℝ) (v : Vec d) : eLen (s • v) = |s| * eLen v := by
  simp only [eLen, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem eLen_single (i : Fin d) : eLen (Pi.single i 1 : Vec d) = 1 := by
  have h : vecNormSq (Pi.single i 1 : Vec d) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  rw [vecNormSq_eq_eLen_sq] at h
  exact (pow_eq_one_iff_of_nonneg (eLen_nonneg _) two_ne_zero).1 h

theorem norm_le_eLen (v : Vec d) : ‖v‖ ≤ eLen v :=
  (pi_norm_le_iff_of_nonneg (eLen_nonneg v)).2 fun i => abs_apply_le_eLen v i

theorem eLen_mulVec_le (A : Mat d) (v : Vec d) : eLen (A *ᵥ v) ≤ opNorm A * eLen v := by
  have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp] at h

theorem eLen_inv_mulVec_le_div {L : Mat d} {ρ : ℝ} (hρ : 0 < ρ) (hL : HasRadiusGE L ρ)
    (hdet : L.det ≠ 0) (v : Vec d) : eLen (L⁻¹ *ᵥ v) ≤ eLen v / ρ := by
  have h := hL (L⁻¹ *ᵥ v)
  rw [mulVec_inv_mulVec hdet, vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq, ← mul_pow] at h
  have h1 := (pow_le_pow_iff_left₀ (mul_nonneg hρ.le (eLen_nonneg _)) (eLen_nonneg _)
    two_ne_zero).1 h
  rw [le_div_iff₀ hρ, mul_comm]
  exact h1

/-! ## Ellipsoids -/

/-- The volume of the unit ball. -/
noncomputable def ballVol (d : ℕ) : ℝ := (volume {w : Vec d | vecNormSq w < 1}).toReal

theorem ballVol_nonneg (d : ℕ) : 0 ≤ ballVol d := ENNReal.toReal_nonneg

theorem volume_ball_ne_top : volume {w : Vec d | vecNormSq w < 1} ≠ ∞ := by
  have h : {w : Vec d | vecNormSq w < 1} ⊆ Metric.closedBall 0 1 := by
    intro w hw
    have h1 : eLen w < 1 := by
      rw [eLen_lt_iff zero_le_one, one_pow]; exact hw
    exact mem_closedBall_zero_iff.2 ((norm_le_eLen w).trans h1.le)
  exact ((measure_mono h).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

theorem volume_ellipsoid (x : Vec d) (M : Mat d) :
    volume (ellipsoid x M) = ENNReal.ofReal (|M.det| * ballVol d) := by
  have h1 : ellipsoid x M =
      (fun y => -x + y) ⁻¹' (Matrix.toLin' M '' {w | vecNormSq w < 1}) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by simp [Matrix.toLin'_apply]⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw, ?_⟩
      rw [Matrix.toLin'_apply] at h
      rw [h, add_neg_cancel_left]
  rw [h1, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin', ballVol,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal volume_ball_ne_top]

theorem det_smul_eq (s : ℝ) (L : Mat d) : (s • L).det = s ^ d * L.det := by
  rw [det_smul, Fintype.card_fin]

theorem volume_ellipsoid_smul_det (x : Vec d) {L : Mat d} (hL : 0 < L.det) {s : ℝ} (hs : 0 ≤ s) :
    volume (ellipsoid x (s • L)) = ENNReal.ofReal (s ^ d * L.det * ballVol d) := by
  rw [volume_ellipsoid, det_smul_eq, abs_of_nonneg (mul_nonneg (pow_nonneg hs _) hL.le)]

theorem measurableSet_ellipsoid_smul {L : Mat d} (hL : L.det ≠ 0) {t : ℝ} (ht : 0 < t)
    (x : Vec d) : MeasurableSet (ellipsoid x (t • L)) := by
  have h : ellipsoid x (t • L) = {y | eLen (L⁻¹ *ᵥ (y - x)) < t} := by
    ext y
    exact mem_ellipsoid_smul_iff hL ht x y
  rw [h]
  have hc : Continuous fun y : Vec d => eLen (L⁻¹ *ᵥ (y - x)) := by
    refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp ?_)
    exact (Matrix.mulVecLin L⁻¹).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  exact (isOpen_lt hc continuous_const).measurableSet

theorem isBounded_ellipsoid (x : Vec d) (M : Mat d) : Bornology.IsBounded (ellipsoid x M) := by
  have h : ellipsoid x M ⊆ (fun w => x + M *ᵥ w) '' Metric.closedBall 0 1 := by
    rintro y ⟨w, hw, rfl⟩
    have h1 : eLen w < 1 := by
      rw [eLen_lt_iff zero_le_one, one_pow]; exact hw
    exact ⟨w, mem_closedBall_zero_iff.2 ((norm_le_eLen w).trans h1.le), rfl⟩
  refine (IsCompact.image (isCompact_closedBall 0 1) ?_).isBounded.subset h
  exact continuous_const.add (Matrix.mulVecLin M).continuous_of_finiteDimensional

theorem finite_cellsMeeting {D : Set (Vec d)} (hD : Bornology.IsBounded D) :
    (cellsMeeting D).Finite := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall 0
  have h : cellsMeeting D ⊆ Set.pi Set.univ fun _ : Fin d =>
      Set.Icc ⌊-R - 1⌋ ⌈R + 1⌉ := by
    rintro z ⟨y, hy, hz⟩ i _
    have h1 : |(z i : ℝ) + y i| ≤ R := by
      have h2 := mem_closedBall_zero_iff.1 (hR hz)
      exact (norm_le_pi_norm (intVec z + y) i).trans h2
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 (hy i)
    constructor
    · have : (⌊-R - 1⌋ : ℝ) ≤ z i := (Int.floor_le _).trans (by linarith [h3.1, h4.2])
      exact_mod_cast this
    · have : (z i : ℝ) ≤ ⌈R + 1⌉ := le_trans (by linarith [h3.2, h4.1]) (Int.le_ceil _)
      exact_mod_cast this
  exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset h

/-! ## Cells and lattice points near a point -/

theorem mem_ellipsoid_of_mem_cellsMeeting {L : Mat d} (hL : HasRadiusGE L 1) {R : ℝ}
    (hR : 0 < R) {x : Vec d} {z : Fin d → ℤ} (hz : z ∈ cellsMeeting (ellipsoid x (R • L))) :
    x ∈ ellipsoid (intVec z) ((R + √d) • L) := by
  have hdet := det_ne_zero_of_hasRadiusGE hL
  have h := eLen_lt_of_mem_cellsMeeting hL hR hz
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  rw [mem_ellipsoid_smul_iff hdet (by linarith), ← neg_sub, mulVec_neg, eLen_neg]
  linarith

/-- The lattice points of a shifted lattice in an ellipsoid are counted by the volume. -/
theorem tsum_indicator_lattice_le {L : Mat d} (hL : HasRadiusGE L 1) {κ : ℝ} (hκ : 0 < κ)
    (c y₁ : Vec d) :
    ∑' q : Fin d → ℤ, (ellipsoid c (κ • L)).indicator (fun _ => (1 : ℝ≥0∞)) (intVec q + y₁) ≤
      volume (ellipsoid c ((κ + √d) • L)) := by
  have hdet := det_ne_zero_of_hasRadiusGE hL
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set E' := ellipsoid c ((κ + √d) • L) with hE'
  have hm : MeasurableSet E' := measurableSet_ellipsoid_smul hdet (by linarith) c
  have h1 : volume E' = ∫⁻ y, E'.indicator (fun _ => (1 : ℝ≥0∞)) (y₁ + y) := by
    rw [lintegral_add_left_eq_self (E'.indicator fun _ => (1 : ℝ≥0∞)) y₁]
    exact (lintegral_indicator_one hm).symm
  rw [h1, lintegral_eq_tsum_cells]
  refine ENNReal.tsum_le_tsum fun q => ?_
  have hvol : volume (halfCell d) = 1 := by
    rw [halfCell, volume_pi_pi]
    simp only [Real.volume_Ico]
    norm_num
  by_cases hq : intVec q + y₁ ∈ ellipsoid c (κ • L)
  · rw [Set.indicator_of_mem hq]
    have h2 : ∀ s ∈ halfCell d, E'.indicator (fun _ => (1 : ℝ≥0∞)) (y₁ + (intVec q + s)) = 1 := by
      intro s hs'
      refine Set.indicator_of_mem ?_ _
      rw [hE', mem_ellipsoid_smul_iff hdet (by linarith)]
      rw [mem_ellipsoid_smul_iff hdet hκ] at hq
      have h3 : y₁ + (intVec q + s) - c = (intVec q + y₁ - c) + s := by abel
      rw [h3, mulVec_add]
      have h4 := (eLen_inv_mulVec_le hL s).trans
        (eLen_le_of_mem_closedCell (halfCell_subset_closedCell hs'))
      have h5 := eLen_add_le (L⁻¹ *ᵥ (intVec q + y₁ - c)) (L⁻¹ *ᵥ s)
      linarith
    rw [setLIntegral_congr_fun measurableSet_halfCell h2, setLIntegral_one, hvol]
  · rw [Set.indicator_of_notMem hq]
    exact zero_le

/-! ## Patches -/

theorem patchMesh_pos (hd : 1 ≤ d) : 0 < patchMesh d := latMesh_pos hd

/-- The number of patches that may contain one point. -/
noncomputable def overlapConst (d : ℕ) : ℝ := (2 * 2 / patchMesh d + 1) ^ d

theorem overlapConst_nonneg (hd : 1 ≤ d) : 0 ≤ overlapConst d := by
  have := patchMesh_pos hd
  unfold overlapConst
  positivity

theorem inv_mulVec_sub_patchCenter {L : Mat d} (hL : L.det ≠ 0) (y : Vec d) (k : Fin d → ℤ) :
    L⁻¹ *ᵥ (y - patchCenter L k) = L⁻¹ *ᵥ y - patchMesh d • intVec k := by
  rw [patchCenter, mulVec_sub, mulVec_smul, inv_mulVec_mulVec hL]

theorem abs_le_of_mem_patch {L : Mat d} (hL : L.det ≠ 0) {y : Vec d} {k : Fin d → ℤ}
    (h : y ∈ patch L k) (i : Fin d) : |patchMesh d * k i - (L⁻¹ *ᵥ y) i| ≤ 2 := by
  rw [patch, mem_ellipsoid_smul_iff hL two_pos, inv_mulVec_sub_patchCenter hL] at h
  have h1 := (abs_apply_le_eLen _ i).trans h.le
  rw [abs_sub_comm]
  exact h1

theorem tsum_indicator_patch_le (hd : 1 ≤ d) {L : Mat d} (hL : L.det ≠ 0) (y : Vec d) :
    ∑' k : Fin d → ℤ, (patch L k).indicator (fun _ => (1 : ℝ≥0∞)) y ≤
      ENNReal.ofReal (overlapConst d) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have h1 : ∑ k ∈ T, (patch L k).indicator (fun _ => (1 : ℝ≥0∞)) y =
      ((T.filter fun k => y ∈ patch L k).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h1, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  refine card_le_of_forall_abs_le (patchMesh_pos hd) two_pos.le (L⁻¹ *ᵥ y) _ fun k hk i => ?_
  exact abs_le_of_mem_patch hL (Finset.mem_filter.1 hk).2 i

/-- Only finitely many patches meet an ellipsoid. -/
theorem finite_patches (hd : 1 ≤ d) {L : Mat d} (hL : L.det ≠ 0) (x : Vec d) {ρ : ℝ}
    (hρ : 0 < ρ) {D : Set (Vec d)} (hD : D ⊆ ellipsoid x (ρ • L)) :
    {k : Fin d → ℤ | ¬ Disjoint (patch L k) D}.Finite := by
  have hϱ := patchMesh_pos hd
  have h : {k : Fin d → ℤ | ¬ Disjoint (patch L k) D} ⊆ Set.pi Set.univ fun i : Fin d =>
      Set.Icc ⌈((L⁻¹ *ᵥ x) i - (2 + ρ)) / patchMesh d⌉
        ⌊((L⁻¹ *ᵥ x) i + (2 + ρ)) / patchMesh d⌋ := by
    intro k hk i _
    obtain ⟨y, hy, hyD⟩ := Set.not_disjoint_iff.1 hk
    have h1 := abs_le.1 (abs_le_of_mem_patch hL hy i)
    have h2 := (mem_ellipsoid_smul_iff hL hρ x y).1 (hD hyD)
    have h3 := abs_le.1 ((abs_apply_le_eLen _ i).trans h2.le)
    rw [mulVec_sub, Pi.sub_apply] at h3
    constructor
    · rw [Int.ceil_le, div_le_iff₀ hϱ]
      linarith [h1.1, h3.1, mul_comm (patchMesh d) (k i : ℝ)]
    · rw [Int.le_floor, le_div_iff₀ hϱ]
      linarith [h1.2, h3.2, mul_comm (patchMesh d) (k i : ℝ)]
  exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset h

end HDHC.CompactK10
