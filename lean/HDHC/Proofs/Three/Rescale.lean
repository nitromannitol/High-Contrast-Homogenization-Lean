module

public import HDHC.Proofs.Compact.AssemblyLongGain

/-!
# Kernels at a shorter length

A mean over a short ellipsoid is a multiple of a mean over a longer one, with a kernel of the same
class.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

variable {d : ℕ}

theorem IsKernel.rescale {k : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel k χ) {σ : ℝ} (hσ : 1 ≤ σ) :
    IsKernel k fun x => (σ ^ k)⁻¹ * χ (σ • x) := by
  have hσ0 : 0 < σ := by linarith
  have hsmul : ContDiff ℝ ∞ fun x : Vec d => χ (σ • x) :=
    hχ.contDiff.comp (contDiff_const_smul σ)
  have hsub : tsupport (fun x => (σ ^ k)⁻¹ * χ (σ • x)) ⊆ (fun x => σ • x) ⁻¹' tsupport χ :=
    (tsupport_mul_subset_right).trans
      (closure_minimal (fun x hx => subset_tsupport _ hx)
        ((isClosed_tsupport χ).preimage (continuous_const_smul σ)))
  refine ⟨contDiff_const.mul hsmul, ?_, fun x hx => ?_, fun j hj i x => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      ((Homeomorph.smulOfNeZero σ hσ0.ne').isCompact_preimage.2 hχ.hasCompactSupport) fun x hx => ?_
    exact hsub (subset_tsupport _ hx)
  · obtain ⟨w, hw, he⟩ := hχ.support (hsub hx)
    rw [zero_add, one_mulVec] at he
    refine ⟨x, ?_, by simp⟩
    have h1 : vecNormSq (σ • x) = σ ^ 2 * vecNormSq x := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : vecNormSq (σ • x) < 1 := by rw [show σ • x = w from he]; exact hw
    rw [h1] at h2
    nlinarith [vecNormSq_nonneg x, one_le_pow₀ (n := 2) hσ]
  · have h1 : coordDeriv 1 i (fun x => (σ ^ k)⁻¹ * χ (σ • x)) x =
        (σ ^ k)⁻¹ * (σ ^ j * coordDeriv 1 i χ (σ • x)) := by
      unfold coordDeriv
      have hg : ContDiff ℝ ∞ fun w : Vec d => χ (σ • x + (1 : Mat d) *ᵥ w) := by
        simp only [one_mulVec]
        exact hχ.contDiff.comp (contDiff_const.add contDiff_id)
      have hf : (fun w : Vec d => (σ ^ k)⁻¹ * χ (σ • (x + (1 : Mat d) *ᵥ w))) =
          fun w => (σ ^ k)⁻¹ • (fun v => χ (σ • x + (1 : Mat d) *ᵥ v)) (σ • w) := by
        funext w
        simp only [one_mulVec, smul_add, smul_eq_mul]
      have hgj : ContDiff ℝ j fun w : Vec d => χ (σ • x + (1 : Mat d) *ᵥ w) :=
        hg.of_le (by exact_mod_cast le_top)
      rw [hf, iteratedFDeriv_const_smul_apply' (a := (σ ^ k)⁻¹)
          (f := fun w => (fun v => χ (σ • x + (1 : Mat d) *ᵥ v)) (σ • w))
          ((hgj.comp (contDiff_const_smul σ)).contDiffAt),
        iteratedFDeriv_comp_const_smul σ hgj]
      simp
    have h2 := hχ.deriv_le j hj i (σ • x)
    rw [h1, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h3 : σ ^ j ≤ σ ^ k := pow_le_pow_right₀ hσ hj
    have h4 : 0 < σ ^ k := by positivity
    rw [inv_mul_le_iff₀ h4, mul_one]
    calc σ ^ j * |coordDeriv 1 i χ (σ • x)| ≤ σ ^ j * 1 := by gcongr
      _ ≤ _ := by rwa [mul_one]

/-- The mean at the matrix `L` as a mean at the matrix `σ L`. -/
theorem kernelMean_rescale {k : ℕ} (χ : Vec d → ℝ) {L : Mat d} (hL : IsUnit L.det) {σ : ℝ}
    (hσ : 1 ≤ σ) (g : Vec d → Vec d) (x : Vec d) :
    kernelMean χ L g x =
      (σ ^ (d + k)) • kernelMean (fun x => (σ ^ k)⁻¹ * χ (σ • x)) (σ • L) g x := by
  have hσ0 : σ ≠ 0 := by linarith
  unfold kernelMean
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 : σ • ((σ • L)⁻¹ *ᵥ (x - y)) = L⁻¹ *ᵥ (x - y) := by
    have : (σ • L)⁻¹ = σ⁻¹ • L⁻¹ := by
      exact Matrix.inv_smul' (A := L) (Units.mk0 σ hσ0) hL
    rw [this, smul_mulVec, smul_smul, mul_inv_cancel₀ hσ0, one_smul]
  simp only [smul_smul, h1, det_smul, Fintype.card_fin]
  congr 1
  rw [mul_inv, pow_add]
  field_simp

end HDHC
