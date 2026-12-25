module

public import HDHC.Defs.Compact.Fields
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Compact.CoordDeriv
import HDHC.Proofs.Compact.KernelDerivative
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# The kernel of a mean at a shorter matrix

Helper of the target `GainThree.Stmt`: a derivative `∂^α_L` of a mean at the matrix `L` is a
multiple of a mean at a longer matrix `L'`, with a kernel of the class `𝔎_{m₀+5}`. The multiple is a
fixed constant times `max(1, ‖L⁻¹L'‖)^{m₀+8}`.
-/

public section

open MeasureTheory Matrix
open scoped ContDiff

namespace HDHC.ThreeGain

private theorem vecNormSq_mulVec_le (X : Mat 3) (w : Vec 3) :
    vecNormSq (X *ᵥ w) ≤ opNorm X ^ 2 * vecNormSq w := by
  have h := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) X).le_opNorm (WithLp.toLp 2 w)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, norm_toLp_sq, norm_toLp_sq] at h2

private theorem norm_mulVec_single_le (X : Mat 3) (j : Fin 3) :
    ‖X *ᵥ Pi.single j 1‖ ≤ opNorm X := by
  refine (pi_norm_le_iff_of_nonneg (opNorm_nonneg X)).2 fun i => ?_
  have h1 : vecNormSq (Pi.single j 1 : Vec 3) = 1 := by
    rw [vecNormSq, vecDot_eq_dotProduct, single_one_dotProduct, Pi.single_eq_same]
  have h2 := vecNormSq_mulVec_le X (Pi.single j 1)
  rw [h1, mul_one] at h2
  have h3 : ((X *ᵥ Pi.single j 1 : Vec 3) i) ^ 2 ≤ vecNormSq (X *ᵥ Pi.single j 1) := by
    rw [vecNormSq, vecDot_eq_dotProduct, dotProduct, sq]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (h3.trans h2) (opNorm_nonneg X)

private theorem abs_det_le (X : Mat 3) : |X.det| ≤ 6 * opNorm X ^ 3 := by
  have h : ∀ i j, |X i j| ≤ opNorm X := by
    intro i j
    have h1 := (norm_le_pi_norm (X *ᵥ Pi.single j 1) i).trans (norm_mulVec_single_le X j)
    rwa [mulVec_single_one] at h1
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := opNorm X) h
  simpa [Nat.factorial] using this

/-- Uniform bounds for the derivatives of the derivatives of a smooth compactly supported kernel. -/
private theorem exists_deriv_bound {χ₀ : Vec 3 → ℝ} (hχ : ContDiff ℝ ∞ χ₀)
    (hs : HasCompactSupport χ₀) (m : ℕ) : ∃ T : ℝ, 0 ≤ T ∧ ∀ k ≤ m, ∀ j : Fin k → Fin 3,
      ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i (coordDeriv 1 j χ₀) y‖ ≤ T := by
  have h : ∀ (k : ℕ) (j : Fin k → Fin 3) (i : ℕ), ∃ C : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ i (coordDeriv 1 j χ₀) y‖ ≤ C := by
    intro k j i
    have h1 : ContDiff ℝ ∞ (coordDeriv 1 j χ₀) := contDiff_coordDeriv 1 j hχ
    have h2 : HasCompactSupport (coordDeriv 1 j χ₀) :=
      hs.of_isClosed_subset (isClosed_tsupport _)
        (KernelDerivative.tsupport_coordDeriv_one_subset χ₀ j)
    exact (h2.iteratedFDeriv i).exists_bound_of_continuous
      (h1.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using h
  have h0 : ∀ k j i, 0 ≤ C k j i := fun k j i => (norm_nonneg _).trans (hC k j i 0)
  refine ⟨∑ k ∈ Finset.range (m + 1), ∑ j : Fin k → Fin 3, ∑ i ∈ Finset.range (m + 1), C k j i,
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => h0 k j i,
    fun k hk j i hi y => (hC k j i y).trans ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => h0 k j i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => h0 k j i)
    (Finset.mem_univ j))
  exact Finset.single_le_sum (fun i _ => h0 k j i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The kernel `z ↦ λ⁻¹ det B χ(B z)` is in `𝔎_m` if `χ` is supported in the unit ball, its
derivatives are bounded by `T`, `‖B⁻¹‖ ≤ 1` and `λ ≥ 6 (T + 1) max(1, ‖B‖)^{m+3}`. -/
private theorem isKernel_comp {χ : Vec 3 → ℝ} {m : ℕ} {T lam : ℝ} {B : Mat 3}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hsupp : tsupport χ ⊆ ellipsoid 0 1)
    (hT0 : 0 ≤ T) (hT : ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ T)
    (hB : IsUnit B.det) (hBinv : opNorm B⁻¹ ≤ 1)
    (hlam : 6 * (T + 1) * max 1 (opNorm B) ^ (m + 3) ≤ lam) :
    IsKernel m fun z => lam⁻¹ * (B.det * χ (B *ᵥ z)) := by
  set g : Vec 3 →L[ℝ] Vec 3 := LinearMap.toContinuousLinearMap (Matrix.toLin' B) with hg
  have hgz : ∀ z, g z = B *ᵥ z := fun z => rfl
  set a : ℝ := max 1 (opNorm B) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hsmooth : ContDiff ℝ ∞ fun z => χ (B *ᵥ z) := hχ.comp g.contDiff
  have hsub : tsupport (fun z => lam⁻¹ * (B.det * χ (B *ᵥ z))) ⊆
      (fun z => B *ᵥ z) ⁻¹' tsupport χ := by
    refine closure_minimal (fun z hz => subset_tsupport _ fun h => hz ?_)
      ((isClosed_tsupport χ).preimage g.continuous)
    simp only [h, mul_zero]
  have hinv : ∀ z, B⁻¹ *ᵥ (B *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  refine ⟨contDiff_const.mul (contDiff_const.mul hsmooth), ?_, fun z hz => ?_, fun i hi q z => ?_⟩
  · have hcompact : IsCompact ((fun y => B⁻¹ *ᵥ y) '' tsupport χ) :=
      hs.image (Matrix.mulVecLin B⁻¹).continuous_of_finiteDimensional
    refine HasCompactSupport.of_support_subset_isCompact hcompact fun z hz => ?_
    exact ⟨B *ᵥ z, hsub (subset_tsupport _ hz), hinv z⟩
  · obtain ⟨w, hw, he⟩ := hsupp (hsub hz)
    rw [zero_add, one_mulVec] at he
    refine ⟨z, ?_, by simp⟩
    have h1 : vecNormSq (B *ᵥ z) < 1 := by
      have e : B *ᵥ z = w := he
      rw [e]
      exact hw
    have h2 := vecNormSq_mulVec_le B⁻¹ (B *ᵥ z)
    rw [hinv] at h2
    have h3 : opNorm B⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (opNorm_nonneg _) hBinv
    exact lt_of_le_of_lt (h2.trans (mul_le_of_le_one_left (vecNormSq_nonneg _) h3)) h1
  · have hcd : coordDeriv 1 q (fun z => lam⁻¹ * (B.det * χ (B *ᵥ z))) z =
        lam⁻¹ * (B.det * iteratedFDeriv ℝ i χ (B *ᵥ z) fun t => B *ᵥ Pi.single (q t) 1) := by
      have h1 : (fun z => lam⁻¹ * (B.det * χ (B *ᵥ z))) =
          (lam⁻¹ * B.det) • (χ ∘ g) := by
        funext y
        simp [mul_assoc, hgz]
      have h2 : ContDiffAt ℝ i (χ ∘ g) z :=
        ((hχ.comp g.contDiff).of_le (by exact_mod_cast le_top)).contDiffAt
      rw [coordDeriv_eq_apply 1 q (contDiff_const.mul (contDiff_const.mul hsmooth))]
      simp only [one_mulVec]
      rw [h1, iteratedFDeriv_const_smul_apply h2,
        g.iteratedFDeriv_comp_right (hχ.of_le (by exact_mod_cast le_top) : ContDiff ℝ i χ) z
          le_rfl]
      simp [hgz, mul_assoc]
    have hprod : ∏ t : Fin i, ‖B *ᵥ Pi.single (q t) 1‖ ≤ a ^ m := by
      calc ∏ t : Fin i, ‖B *ᵥ Pi.single (q t) 1‖ ≤ ∏ _t : Fin i, a :=
            Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ =>
              (norm_mulVec_single_le B (q t)).trans (le_max_right _ _)
        _ = a ^ i := by simp
        _ ≤ a ^ m := pow_le_pow_right₀ ha1 hi
    have hD : |iteratedFDeriv ℝ i χ (B *ᵥ z) fun t => B *ᵥ Pi.single (q t) 1| ≤ T * a ^ m := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (hT i hi _) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hT0
    have hdet : |B.det| ≤ 6 * a ^ 3 :=
      (abs_det_le B).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (opNorm_nonneg B) (le_max_right _ _) 3) (by norm_num))
    rw [hcd, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hlam0.le), inv_mul_le_iff₀ hlam0,
      mul_one]
    refine le_trans (mul_le_mul hdet hD (abs_nonneg _) (by positivity)) (le_trans ?_ hlam)
    have : 6 * a ^ 3 * (T * a ^ m) = 6 * T * a ^ (m + 3) := by rw [pow_add]; ring
    rw [this]
    gcongr
    linarith

/-- A derivative `∂^α_L` of the mean at `L` with the kernel `χ₀` is `λ` times a mean at the longer
matrix `L'`, with a kernel of `𝔎_{m₀+5}` and `λ ≤ M max(1, ‖L⁻¹L'‖)^{m₀+8}`. The constant `M`
depends on `χ₀` and `m₀` only. -/
theorem exists_kernel_change {χ₀ : Vec 3 → ℝ} (hχ₀ : IsBump χ₀) (m₀ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ m₀ + 5, ∀ j : Fin k → Fin 3, ∀ L L' : Mat 3, 0 < L.det → 0 < L'.det →
      opNorm (L'⁻¹ * L) ≤ 1 → ∀ x : Vec 3, ∃ (χ : Vec 3 → ℝ) (lam : ℝ),
        IsKernel (m₀ + 5) χ ∧ 0 ≤ lam ∧ lam ≤ M * max 1 (opNorm (L⁻¹ * L')) ^ (m₀ + 8) ∧
        ∀ g : Vec 3 → Vec 3, LocallyIntegrable g →
          coordDeriv L j (kernelMean χ₀ L g) x = lam • kernelMean χ L' g x := by
  have hs : HasCompactSupport χ₀ := by
    have hcomp : IsCompact ((fun w : Vec 3 => w) '' Metric.closedBall 0 1) :=
      (isCompact_closedBall _ _).image continuous_id
    refine hcomp.of_isClosed_subset (isClosed_tsupport _) fun y hy => ?_
    obtain ⟨w, hw, he⟩ := hχ₀.support hy
    rw [zero_add, one_mulVec] at he
    refine ⟨y, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, he]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h1 : w i ^ 2 ≤ vecNormSq w := by
      rw [vecNormSq, vecDot_eq_dotProduct, dotProduct, sq]
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (h1.trans (by rw [one_pow]; exact le_of_lt hw)) zero_le_one
  obtain ⟨T, hT0, hT⟩ := exists_deriv_bound hχ₀.contDiff hs (m₀ + 5)
  refine ⟨6 * (T + 1), by positivity, fun k hk j L L' hL hL' hle x => ?_⟩
  set χk := coordDeriv 1 j χ₀ with hχk
  set B : Mat 3 := L⁻¹ * L' with hB
  have hLu : IsUnit L.det := hL.ne'.isUnit
  have hL'u : IsUnit L'.det := hL'.ne'.isUnit
  have hBdet : B.det = L.det⁻¹ * L'.det := by
    rw [hB, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  have hBu : IsUnit B.det := by
    rw [hBdet]
    exact (mul_pos (inv_pos.2 hL) hL').ne'.isUnit
  have hBinv : B⁻¹ = L'⁻¹ * L := by rw [hB, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hLu]
  set lam : ℝ := 6 * (T + 1) * max 1 (opNorm B) ^ (m₀ + 8) with hlam
  have hlam0 : 0 < lam := by
    have : 0 < max 1 (opNorm B) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  refine ⟨fun z => lam⁻¹ * (B.det * χk (B *ᵥ z)), lam, ?_, hlam0.le, le_rfl, fun g hg => ?_⟩
  · refine isKernel_comp (contDiff_coordDeriv 1 j hχ₀.contDiff)
      (hs.of_isClosed_subset (isClosed_tsupport _)
        (KernelDerivative.tsupport_coordDeriv_one_subset χ₀ j))
      ((KernelDerivative.tsupport_coordDeriv_one_subset χ₀ j).trans hχ₀.support) hT0
      (hT k hk j) hBu (hBinv ▸ hle) (le_of_eq ?_)
    rw [hlam]
  · rw [KernelDerivative.coordDeriv_kernelMean hχ₀.contDiff hs hL hg]
    unfold kernelMean
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have h1 : B *ᵥ (L'⁻¹ *ᵥ (x - y)) = L⁻¹ *ᵥ (x - y) := by
      rw [mulVec_mulVec, hB, Matrix.mul_assoc, mul_nonsing_inv _ hL'u, Matrix.mul_one]
    simp only [smul_smul, h1, hBdet, ← hχk]
    congr 1
    field_simp

end HDHC.ThreeGain
