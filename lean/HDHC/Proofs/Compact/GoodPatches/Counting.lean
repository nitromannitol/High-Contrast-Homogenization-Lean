module

public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.RadiusCovering.Geometry

/-!
# Counting patches and cells

Helper of `GoodPatches.Stmt` and `RandomLoads.Stmt`: the patches near a ball, the cells of the
region of one patch and the patches whose region contains one cell are polynomially many (node C1a).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK5

open CompactK2

variable {d : ℕ}

/-- The points of `ϱ ℤ^d` within `R` of a point, in each coordinate, lie in a finite set with
polynomially many elements. -/
theorem exists_finset_lattice {ϱ R : ℝ} (hϱ : 0 < ϱ) (hR : 0 ≤ R) (η : Vec d) :
    ∃ T : Finset (Fin d → ℤ), (∀ k : Fin d → ℤ, (∀ i, |ϱ * k i - η i| ≤ R) → k ∈ T) ∧
      (T.card : ℝ) ≤ (2 * R / ϱ + 1) ^ d := by
  classical
  set T : Finset (Fin d → ℤ) :=
    (Finset.Icc (fun i => ⌈(η i - R) / ϱ⌉) fun i => ⌊(η i + R) / ϱ⌋).filter
      fun k => ∀ i, |ϱ * k i - η i| ≤ R with hT
  refine ⟨T, fun k hk => ?_, card_le_of_forall_abs_le hϱ hR η T fun k hk =>
    (Finset.mem_filter.1 hk).2⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩, hk⟩
  · rw [Int.ceil_le, div_le_iff₀ hϱ]
    have := (abs_le.1 (hk i)).1
    linarith
  · rw [Int.le_floor, le_div_iff₀ hϱ]
    have := (abs_le.1 (hk i)).2
    linarith

theorem patchMesh_pos (hd : 1 ≤ d) : 0 < patchMesh d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold patchMesh
  positivity

theorem inv_mulVec_patchCenter {L : Mat d} (hL : L.det ≠ 0) (k : Fin d → ℤ) :
    L⁻¹ *ᵥ patchCenter L k = patchMesh d • intVec k := by
  rw [patchCenter, mulVec_smul, inv_mulVec_mulVec hL]

/-- A patch that meets the ball of radius `R` about `y₀` has its index in a box. -/
theorem exists_finset_patches_near (hd : 1 ≤ d) {L : Mat d} (hL : HasRadiusGE L 1) {R : ℝ}
    (hR : 0 < R) (y₀ : Vec d) :
    ∃ T : Finset (Fin d → ℤ),
      (∀ k, (patch L k ∩ ellipsoid y₀ (R • 1)).Nonempty → k ∈ T) ∧
      (T.card : ℝ) ≤ (2 * (R + 2) / patchMesh d + 1) ^ d := by
  have hdet := det_ne_zero_of_hasRadiusGE hL
  obtain ⟨T, hT, hc⟩ := exists_finset_lattice (patchMesh_pos hd) (by linarith : 0 ≤ R + 2)
    (L⁻¹ *ᵥ y₀)
  refine ⟨T, fun k ⟨w, hw, hw'⟩ => hT k fun i => ?_, hc⟩
  rw [patch, mem_ellipsoid_smul_iff hdet two_pos] at hw
  rw [mem_ellipsoid_smul_iff (by simp) hR, inv_one, one_mulVec] at hw'
  have h1 := (eLen_inv_mulVec_le hL (w - y₀)).trans hw'.le
  have h2 := eLen_sub_le (L⁻¹ *ᵥ patchCenter L k) (L⁻¹ *ᵥ w) (L⁻¹ *ᵥ y₀)
  rw [← mulVec_sub L⁻¹ w y₀, eLen_sub_comm (L⁻¹ *ᵥ patchCenter L k) (L⁻¹ *ᵥ w)] at h2
  have h3 : eLen (L⁻¹ *ᵥ w - L⁻¹ *ᵥ patchCenter L k) < 2 := by rwa [← mulVec_sub]
  have h4 := (abs_apply_le_eLen (L⁻¹ *ᵥ patchCenter L k - L⁻¹ *ᵥ y₀) i).trans
    (h2.trans (by linarith : _ ≤ R + 2))
  rwa [inv_mulVec_patchCenter hdet] at h4

theorem eLen_mulVec_le (L : Mat d) (v : Vec d) : eLen (L *ᵥ v) ≤ opNorm L * eLen v := by
  have h := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) L).le_opNorm (WithLp.toLp 2 v)
  rw [toEuclideanCLM_toLp] at h
  exact h

theorem opNorm_nonneg' (L : Mat d) : 0 ≤ opNorm L := norm_nonneg _

/-- The region of one patch meets polynomially many cells. -/
theorem exists_finset_patchCells {L : Mat d} (hL : HasRadiusGE L 1) {Γ : ℝ} (hΓ : 0 < Γ)
    (k : Fin d → ℤ) :
    ∃ T : Finset (Fin d → ℤ), (∀ z ∈ patchCells L Γ k, z ∈ T) ∧
      (T.card : ℝ) ≤ (2 * (opNorm L * (Γ + √d / 2)) + 1) ^ d := by
  have hdet := det_ne_zero_of_hasRadiusGE hL
  have hR : 0 ≤ opNorm L * (Γ + √d / 2) :=
    mul_nonneg (opNorm_nonneg' L) (by positivity)
  obtain ⟨T, hT, hc⟩ := exists_finset_lattice one_pos hR (patchCenter L k)
  refine ⟨T, fun z hz => hT z fun i => ?_, by simpa using hc⟩
  have h1 := eLen_lt_of_mem_cellsMeeting hL hΓ hz
  have h2 := eLen_mulVec_le L (L⁻¹ *ᵥ (intVec z - patchCenter L k))
  rw [mulVec_inv_mulVec hdet] at h2
  have h3 := (abs_apply_le_eLen _ i).trans
    (h2.trans (mul_le_mul_of_nonneg_left h1.le (opNorm_nonneg' L)))
  simpa [intVec, Pi.sub_apply] using h3

/-- A cell lies in the region of polynomially many patches. -/
theorem exists_finset_patches_of_cell (hd : 1 ≤ d) {L : Mat d} (hL : HasRadiusGE L 1) {Γ : ℝ}
    (hΓ : 0 < Γ) (z : Fin d → ℤ) :
    ∃ T : Finset (Fin d → ℤ), (∀ k, z ∈ patchCells L Γ k → k ∈ T) ∧
      (T.card : ℝ) ≤ (2 * (Γ + √d / 2) / patchMesh d + 1) ^ d := by
  have hdet := det_ne_zero_of_hasRadiusGE hL
  obtain ⟨T, hT, hc⟩ := exists_finset_lattice (patchMesh_pos hd)
    (by positivity : (0 : ℝ) ≤ Γ + √d / 2) (L⁻¹ *ᵥ intVec z)
  refine ⟨T, fun k hz => hT k fun i => ?_, hc⟩
  have h1 := eLen_lt_of_mem_cellsMeeting hL hΓ hz
  rw [mulVec_sub, inv_mulVec_patchCenter hdet, eLen_sub_comm] at h1
  exact (abs_apply_le_eLen _ i).trans h1.le

theorem hasRadiusGE_mono {L : Mat d} {ρ ρ' : ℝ} (h : HasRadiusGE L ρ) (h0 : 0 ≤ ρ')
    (h1 : ρ' ≤ ρ) : HasRadiusGE L ρ' := fun w =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2)
    (by rw [vecNormSq_eq_eLen_sq]; positivity)).trans (h w)

end HDHC.CompactK5
