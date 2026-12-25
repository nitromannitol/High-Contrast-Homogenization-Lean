module

public import HDHC.Defs.SanityLinear

/-!
# Operator norms and square roots

Helper of the target `ShapeAxioms.Stmt`: the facts on `opNorm` and `psdSqrt` that turn bounds for
the quadratic forms of `M_U` into the bounds of the lemma.
-/

public section

open Matrix

namespace HDHC.CompactK1

variable {d : ℕ}

theorem vecNormSq_eq_dotProduct' (w : Vec d) : vecNormSq w = w ⬝ᵥ w := by
  rw [vecNormSq, vecDot_eq_dotProduct]

theorem vecNormSq_nonneg' (w : Vec d) : 0 ≤ vecNormSq w := by
  rw [vecNormSq_eq_dotProduct']
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

theorem vecNormSq_smul (t : ℝ) (w : Vec d) : vecNormSq (t • w) = t ^ 2 * vecNormSq w := by
  simp only [vecNormSq_eq_dotProduct', smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem vecNormSq_psdSqrt {M : Mat d} (hM : M.PosSemidef) (w : Vec d) :
    vecNormSq (psdSqrt M *ᵥ w) = w ⬝ᵥ (M *ᵥ w) := by
  rw [vecNormSq_eq_dotProduct', vecDot_mulVec_left, psdSqrt_transpose, mulVec_mulVec,
    psdSqrt_mul_self hM]

theorem opNorm_le_of_sq {X : Mat d} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ w, vecNormSq (X *ᵥ w) ≤ t ^ 2 * vecNormSq w) : opNorm X ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg ht (norm_nonneg _))
  have h1 := h x.ofLp
  rw [← norm_toLp_sq, ← norm_toLp_sq] at h1
  rw [mul_pow]
  exact h1

open scoped Matrix.Norms.L2Operator in
theorem opNorm_transpose (X : Mat d) : opNorm Xᵀ = opNorm X := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact l2_opNorm_conjTranspose X

theorem opNorm_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (X : Mat d) : opNorm (t • X) = t * opNorm X := by
  rw [opNorm, opNorm, map_smul, norm_smul, Real.norm_of_nonneg ht]

theorem isUnit_det_psdSqrt {M : Mat d} (hM : M.PosDef) : IsUnit (psdSqrt M).det := by
  refine (isUnit_iff_isUnit_det _).1 (isUnit_of_mul_isUnit_left (y := psdSqrt M) ?_)
  rw [psdSqrt_mul_self hM.posSemidef]
  exact hM.isUnit

/-- If the form of `N` is at most `t` times the form of `M`, then `‖A_M⁻¹ A_N‖ ≤ √t`. -/
theorem opNorm_inv_psdSqrt_mul {M N : Mat d} (hM : M.PosDef) (hN : N.PosDef) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ w : Vec d, w ⬝ᵥ (N *ᵥ w) ≤ t * (w ⬝ᵥ (M *ᵥ w))) :
    opNorm ((psdSqrt M)⁻¹ * psdSqrt N) ≤ √t := by
  rw [← opNorm_transpose, transpose_mul, transpose_nonsing_inv, psdSqrt_transpose,
    psdSqrt_transpose]
  refine opNorm_le_of_sq (Real.sqrt_nonneg t) fun w => ?_
  rw [Real.sq_sqrt ht, ← mulVec_mulVec, vecNormSq_psdSqrt hN.posSemidef]
  refine (h _).trans_eq ?_
  rw [← vecNormSq_psdSqrt hM.posSemidef, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_det_psdSqrt hM), one_mulVec]

end HDHC.CompactK1
