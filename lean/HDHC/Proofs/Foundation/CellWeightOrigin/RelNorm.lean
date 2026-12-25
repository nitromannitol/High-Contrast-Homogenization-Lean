module

public import HDHC.Defs.Foundation

/-!
# A bound of forms bounds the relative norm

Helper for `HDHC.CellWeightOrigin.Stmt`: if `0 ≤ A ≤ t E`, then `‖E^{-1/2} A E^{-1/2}‖ ≤ t`. This is
one direction of `HDHC.RelNormLoewner.Stmt`, proved here so that the weights do not depend on it.
-/

public section

open Matrix

namespace HDHC.F2

variable {d : ℕ}

private theorem blockForm_eq_dotProduct (A : BlockMat d) (x : BlockCoord d → ℝ) :
    blockForm A (fun i => x (Sum.inl i), fun i => x (Sum.inr i)) = x ⬝ᵥ (blockFull A *ᵥ x) := by
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul, blockFull, mulVec,
    dotProduct, of_apply, Pi.add_apply, Fintype.sum_sum_type, blockMatEntry]

private theorem isHermitian_blockFull {A : BlockMat d} (hA : IsSymmetricBlockMat A) :
    (blockFull A).IsHermitian := by
  ext i j
  simpa [blockFull] using hA j i

private theorem posDef_blockFull {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hp : BlockPosDef E) : (blockFull E).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_blockFull hE) fun x hx => ?_
  rw [star_trivial, ← blockForm_eq_dotProduct]
  refine hp _ fun h => hx (funext fun i => ?_)
  rcases i with i | i
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrArg Prod.snd h) i

/-- A positive semidefinite matrix with `x · B x ≤ t |x|²` satisfies `|B x|² ≤ t² |x|²`. -/
private theorem dotProduct_mulVec_self_le {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (h0 : ∀ x, 0 ≤ x ⬝ᵥ (B *ᵥ x)) {t : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤ t * (x ⬝ᵥ x)) (x : ι → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ t ^ 2 * (x ⬝ᵥ x) := by
  set y := B *ᵥ x with hy
  have hsymm : x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ y := by
    have hT : Bᵀ = B := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hB
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, ← hy]
  have hquad : ∀ s : ℝ, 0 ≤ (y ⬝ᵥ (B *ᵥ y)) * (s * s) + (2 * (y ⬝ᵥ y)) * s +
      x ⬝ᵥ (B *ᵥ x) := by
    intro s
    refine (h0 (x + s • y)).trans_eq ?_
    rw [mulVec_add, mulVec_smul, ← hy]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hsymm]
    ring
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hy0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : (y ⬝ᵥ (B *ᵥ y)) * (x ⬝ᵥ (B *ᵥ x)) ≤ (t * (y ⬝ᵥ y)) * (t * (x ⬝ᵥ x)) :=
    mul_le_mul (h1 y) (h1 x) (h0 x) (mul_nonneg ht hy0)
  have h3 : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (y ⬝ᵥ y) * (t ^ 2 * (x ⬝ᵥ x)) := by nlinarith
  rcases hy0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg t) hx0
  · exact le_of_mul_le_mul_left h3 h

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem blockRelNorm_le_of_blockForm_le {A E : BlockMat d} (hA : IsSymmetricBlockMat A)
    (hA0 : ∀ b, 0 ≤ blockForm A b) (hE : IsSymmetricBlockMat E) (hp : BlockPosDef E) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ b, blockForm A b ≤ t * blockForm E b) : blockRelNorm A E ≤ t := by
  have hM := posDef_blockFull hE hp
  have hdet : IsUnit (blockFull E).det := hM.det_pos.ne'.isUnit
  set C : Matrix (BlockCoord d) (BlockCoord d) ℝ := CFC.sqrt (blockFull E)⁻¹ with hC
  have hC0 : (0 : Matrix (BlockCoord d) (BlockCoord d) ℝ) ≤ (blockFull E)⁻¹ :=
    hM.inv.posSemidef.nonneg
  have hCC : C * C = (blockFull E)⁻¹ := CFC.sqrt_mul_sqrt_self _ hC0
  have hCh : C.IsHermitian := (CFC.sqrt_nonneg (blockFull E)⁻¹).posSemidef.isHermitian
  have hCT : Cᵀ = C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hCh
  have hCdet : IsUnit C.det := by
    refine isUnit_of_mul_isUnit_left (y := C.det) ?_
    rw [← det_mul, hCC]
    exact isUnit_nonsing_inv_det _ hdet
  have hCMC : C * blockFull E * C = 1 := by
    have h1 : C * blockFull E * C * C = 1 * C := by
      rw [Matrix.one_mul, Matrix.mul_assoc (C * blockFull E), hCC,
        Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    calc C * blockFull E * C = C * blockFull E * C * C * C⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right _ _ hCdet).symm
      _ = 1 := by rw [h1, Matrix.one_mul, Matrix.mul_nonsing_inv _ hCdet]
  have hform : ∀ (N : Matrix (BlockCoord d) (BlockCoord d) ℝ) (x : BlockCoord d → ℝ),
      x ⬝ᵥ ((C * N * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (N *ᵥ (C *ᵥ x)) := by
    intro N x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hCT]
  set B := C * blockFull A * C with hB
  have hBh : B.IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul C (isHermitian_blockFull hA)
    rwa [hCh.eq] at this
  have hB0 : ∀ x, 0 ≤ x ⬝ᵥ (B *ᵥ x) := fun x => by
    rw [hform, ← blockForm_eq_dotProduct]
    exact hA0 _
  have hB1 : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤ t * (x ⬝ᵥ x) := fun x => by
    have h1 := h (fun i => (C *ᵥ x) (Sum.inl i), fun i => (C *ᵥ x) (Sum.inr i))
    rw [blockForm_eq_dotProduct, blockForm_eq_dotProduct, ← hform, ← hform, hCMC,
      one_mulVec] at h1
    exact h1
  unfold blockRelNorm
  rw [← hC, ← hB]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg ht (norm_nonneg _))
  have hn : ∀ w : EuclideanSpace ℝ (BlockCoord d), ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := fun w => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq _
  rw [mul_pow, hn, hn, ofLp_toEuclideanCLM]
  exact dotProduct_mulVec_self_le hBh hB0 ht hB1 _

end HDHC.F2
