module

public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Compact.RadiusCovering.Geometry

/-!
# The patches of a lower level that meet an ellipsoid of the upper level

Supports and volumes: the matrix `M` is `R A_U`, the matrix `L` is `L_Z`, and `|M⁻¹ L v| ≤ Q |v|`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal

namespace HDHC

namespace TrialLoad

variable {d : ℕ}

theorem eLen_smul (t : ℝ) (v : Vec d) : eLen (t • v) = |t| * eLen v := norm_smul t _

/-- Half open unit cells with center in `T` are disjoint. -/
theorem tsum_one_le_volume (T : Set (Fin d → ℤ)) {D : Set (Vec d)}
    (hD : ∀ z ∈ T, ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → y ∈ D) :
    ∑' _z : T, (1 : ℝ≥0∞) ≤ volume D := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let q : T → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Ico ((z : Fin d → ℤ) i - 1 / 2 : ℝ) ((z : Fin d → ℤ) i + 1 / 2)
  have hvol : ∀ z, volume (q z) = 1 := fun z => by
    rw [Real.volume_pi_Ico]
    simp only [show ∀ t : ℝ, t + 1 / 2 - (t - 1 / 2) = 1 by intro t; ring]
    simp
  have hdisj : Set.PairwiseDisjoint (F : Set T) q := by
    intro z _ z' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y h h'
    refine hne (Subtype.ext (funext fun i => ?_))
    have h1 := h i (Set.mem_univ i)
    have h2 := h' i (Set.mem_univ i)
    simp only [Set.mem_Ico] at h1 h2
    have h3 : ((z : Fin d → ℤ) i : ℝ) < (z' : Fin d → ℤ) i + 1 := by linarith
    have h4 : ((z' : Fin d → ℤ) i : ℝ) < (z : Fin d → ℤ) i + 1 := by linarith
    norm_cast at h3 h4
    omega
  calc ∑ _z ∈ F, (1 : ℝ≥0∞) = ∑ z ∈ F, volume (q z) := by simp only [hvol]
    _ = volume (⋃ z ∈ F, q z) := (measure_biUnion_finset hdisj fun z _ =>
        MeasurableSet.univ_pi fun i => measurableSet_Ico).symm
    _ ≤ volume D := measure_mono (Set.iUnion₂_subset fun z _ y hy => hD z z.2 y fun i => by
        have h1 := hy i (Set.mem_univ i)
        simp only [Set.mem_Ico] at h1
        rw [abs_le]
        constructor <;> linarith)

/-- The patches that meet the set `D`. -/
def patchesMeeting (L : Mat d) (D : Set (Vec d)) : Set (Fin d → ℤ) := {k | ¬ Disjoint (patch L k) D}

variable {L M : Mat d} {Q : ℝ} {x₀ : Vec d} {D : Set (Vec d)}

theorem eLen_patchCenter_lt (hM : M.det ≠ 0) (hQ : 0 ≤ Q)
    (hop : ∀ v, eLen (M⁻¹ *ᵥ (L *ᵥ v)) ≤ Q * eLen v) (hD : D ⊆ ellipsoid x₀ M) {k : Fin d → ℤ}
    (hk : k ∈ patchesMeeting L D) : eLen (M⁻¹ *ᵥ (patchCenter L k - x₀)) < 1 + 2 * Q := by
  obtain ⟨p, ⟨w, hw, hp⟩, hpD⟩ := Set.not_disjoint_iff.1 hk
  have h1 : eLen (M⁻¹ *ᵥ (p - x₀)) < 1 := by
    have := hD hpD
    rw [← one_smul ℝ M] at this
    exact (mem_ellipsoid_smul_iff hM one_pos x₀ p).1 this
  have hw1 : eLen w < 1 := (eLen_lt_iff zero_le_one).2 (by simpa using hw)
  have h2 : M⁻¹ *ᵥ (patchCenter L k - x₀) = M⁻¹ *ᵥ (p - x₀) + M⁻¹ *ᵥ (L *ᵥ ((-2 : ℝ) • w)) := by
    rw [← mulVec_add]
    congr 1
    rw [hp, smul_mulVec, mulVec_smul, neg_smul]
    abel
  rw [h2]
  refine (eLen_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h1 ((hop _).trans ?_))
  rw [eLen_smul]
  norm_num
  nlinarith

theorem patchCells_subset (hM : M.det ≠ 0) (hQ : 0 ≤ Q)
    (hop : ∀ v, eLen (M⁻¹ *ᵥ (L *ᵥ v)) ≤ Q * eLen v) (hD : D ⊆ ellipsoid x₀ M) {Γ : ℝ}
    (hΓ : 0 ≤ Γ) {k : Fin d → ℤ} (hk : k ∈ patchesMeeting L D) :
    patchCells L Γ k ⊆ cellsMeeting (ellipsoid x₀ ((1 + 2 * Q + Q * Γ) • M)) := by
  rintro z ⟨y, hy, w, hw, hz⟩
  refine ⟨y, hy, (mem_ellipsoid_smul_iff hM (by positivity) x₀ _).2 ?_⟩
  have hw1 : eLen w < 1 := (eLen_lt_iff zero_le_one).2 (by simpa using hw)
  have h2 : M⁻¹ *ᵥ (intVec z + y - x₀) =
      M⁻¹ *ᵥ (patchCenter L k - x₀) + M⁻¹ *ᵥ (L *ᵥ (Γ • w)) := by
    rw [← mulVec_add]
    congr 1
    rw [hz, smul_mulVec, mulVec_smul]
    abel
  rw [h2]
  refine (eLen_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
    (eLen_patchCenter_lt hM hQ hop hD hk) ((hop _).trans ?_))
  rw [eLen_smul, abs_of_nonneg hΓ]
  gcongr
  exact mul_le_of_le_one_right hΓ hw1.le

theorem patchMesh_pos (hd : 1 ≤ d) : 0 < patchMesh d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold patchMesh
  positivity

/-- The sum of the volumes of the patches that meet a subset of `x₀ + M B(0,1)`. -/
theorem exists_tsum_volume_patch_le (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (L M : Mat d) (Q : ℝ) (x₀ : Vec d) (D : Set (Vec d)), L.det ≠ 0 → M.det ≠ 0 → 1 ≤ Q →
      (∀ v, eLen (M⁻¹ *ᵥ (L *ᵥ v)) ≤ Q * eLen v) → D ⊆ ellipsoid x₀ M →
      ∑' k : patchesMeeting L D, volume (patch L k) ≤
        ENNReal.ofReal (C * Q ^ d) * volume (ellipsoid x₀ M) := by
  have hϱ := patchMesh_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set v := (volume (eucBall d)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hvb : volume (eucBall d) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal volume_eucBall_lt_top.ne).symm
  refine ⟨1 + 2 ^ d * v * (patchMesh d ^ d)⁻¹ * 4 ^ d, le_add_of_nonneg_right (by positivity), ?_⟩
  intro L M Q x₀ D hL hM hQ hop hD
  set N : Mat d := patchMesh d • L with hN
  have hNd : N.det = patchMesh d ^ d * L.det := by rw [hN, det_smul, Fintype.card_fin]
  have hN0 : N.det ≠ 0 := by rw [hNd]; exact mul_ne_zero (by positivity) hL
  have hcount : ∑' _k : patchesMeeting L D, (1 : ℝ≥0∞) ≤
      volume (Matrix.toLin' N ⁻¹' ellipsoid x₀ ((4 * Q) • M)) := by
    refine tsum_one_le_volume _ fun k hk y hy => ?_
    rw [Set.mem_preimage, Matrix.toLin'_apply]
    refine (mem_ellipsoid_smul_iff hM (by positivity) x₀ _).2 ?_
    have h2 : M⁻¹ *ᵥ (N *ᵥ y - x₀) = M⁻¹ *ᵥ (patchCenter L k - x₀) +
        M⁻¹ *ᵥ (L *ᵥ (patchMesh d • (y - intVec k))) := by
      rw [← mulVec_add]
      congr 1
      rw [hN, patchCenter, smul_mulVec, mulVec_smul, mulVec_sub, smul_sub]
      abel
    have h3 : eLen (y - intVec k) ≤ √d / 2 := eLen_le_of_mem_closedCell fun i => hy i
    have h4 : patchMesh d * (√d / 2) = 1 / 8 := by
      have : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
      unfold patchMesh
      field_simp
      norm_num
    rw [h2]
    refine (eLen_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le
      (eLen_patchCenter_lt hM (by linarith) hop hD hk) (hop _)).trans_le ?_)
    rw [eLen_smul, abs_of_pos hϱ]
    have h5 : patchMesh d * eLen (y - intVec k) ≤ 1 / 8 := by
      rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hϱ.le
    nlinarith
  have hpatch : ∀ k, volume (patch L k) = ENNReal.ofReal (2 ^ d * |L.det| * v) := fun k => by
    rw [patch, volume_ellipsoid, det_smul, Fintype.card_fin, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ d), hvb, ← ENNReal.ofReal_mul (by positivity)]
  calc ∑' k : patchesMeeting L D, volume (patch L k)
      = (∑' _k : patchesMeeting L D, (1 : ℝ≥0∞)) * ENNReal.ofReal (2 ^ d * |L.det| * v) := by
        rw [← ENNReal.tsum_mul_right]
        simp only [hpatch, one_mul]
    _ ≤ ENNReal.ofReal |N.det⁻¹| * (ENNReal.ofReal ((4 * Q) ^ d) * volume (ellipsoid x₀ M)) *
        ENNReal.ofReal (2 ^ d * |L.det| * v) := by
        gcongr
        refine hcount.trans (le_of_eq ?_)
        rw [Measure.addHaar_preimage_linearMap _ (by rw [LinearMap.det_toLin']; exact hN0),
          LinearMap.det_toLin', HDHC.volume_ellipsoid_smul x₀ M (by positivity)]
    _ = ENNReal.ofReal (2 ^ d * v * (patchMesh d ^ d)⁻¹ * 4 ^ d * Q ^ d) *
        volume (ellipsoid x₀ M) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), mul_right_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hL0 : |L.det| ≠ 0 := abs_ne_zero.2 hL
        rw [abs_inv, hNd, abs_mul, abs_of_pos (by positivity : 0 < patchMesh d ^ d), mul_pow]
        field_simp
    _ ≤ _ := by
        gcongr
        linarith

end TrialLoad

end HDHC
