module

public import HDHC.Proofs.Foundation.MeanSubadditive
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# The relative norm bounds the quadratic form

Used for `FiniteResponse.Stmt`: `b · A b ≤ ‖E^{-1/2} A E^{-1/2}‖ (b · E b)` for symmetric positive
definite `E`. This is one direction of `RelNormLoewner.Stmt`.
-/

public section

open Matrix

namespace HDHC

variable {d : ℕ}

theorem FiniteResponse.blockForm_eq_dotProduct (E : BlockMat d) (b : BlockVec d) :
    blockForm E b = Sum.elim b.1 b.2 ⬝ᵥ (blockFull E *ᵥ Sum.elim b.1 b.2) := by
  rw [MeanSubadditive.blockForm_eq_sum]
  simp only [dotProduct, mulVec, blockFull, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- `y · M y ≤ ‖M‖ (y · y)`. -/
theorem FiniteResponse.dotProduct_mulVec_le_norm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (y : n → ℝ) :
    y ⬝ᵥ (M *ᵥ y) ≤ ‖toEuclideanCLM (n := n) (𝕜 := ℝ) M‖ * (y ⬝ᵥ y) := by
  set T := toEuclideanCLM (n := n) (𝕜 := ℝ) M with hT
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 y with hv
  have h1 : inner ℝ v (T v) = y ⬝ᵥ (M *ᵥ y) := by
    rw [hT, hv, toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial,
      dotProduct_comm]
  have h2 : ‖v‖ ^ 2 = y ⬝ᵥ y := by
    rw [← real_inner_self_eq_norm_sq, hv, EuclideanSpace.inner_toLp_toLp, star_trivial]
  calc y ⬝ᵥ (M *ᵥ y) = inner ℝ v (T v) := h1.symm
    _ ≤ ‖v‖ * ‖T v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
    _ = ‖T‖ * (y ⬝ᵥ y) := by rw [← h2]; ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem FiniteResponse.blockForm_le_relNorm (A : BlockMat d) {E : BlockMat d}
    (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) (b : BlockVec d) :
    blockForm A b ≤ blockRelNorm A E * blockForm E b := by
  have hPD : (blockFull E).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · exact IsHermitian.ext fun i j => by
        simpa [blockFull] using hE j i
    · set b' : BlockVec d := (x ∘ Sum.inl, x ∘ Sum.inr) with hb'
      have hx' : Sum.elim b'.1 b'.2 = x := Sum.elim_comp_inl_inr x
      have hb0 : b' ≠ 0 := by
        intro h0
        refine hx ?_
        rw [← hx', h0]
        funext i
        cases i <;> rfl
      have h := hpos b' hb0
      rw [FiniteResponse.blockForm_eq_dotProduct, hx'] at h
      simpa only [star_trivial] using h
  set T : Matrix (BlockCoord d) (BlockCoord d) ℝ := CFC.sqrt (blockFull E)⁻¹ with hTdef
  have hTT : T * T = (blockFull E)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.2 hPD.inv.posSemidef)
  have hTsymm : Tᵀ = T := by
    have h := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (blockFull E)⁻¹)).isHermitian
    rwa [← hTdef, IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hEdet : IsUnit (blockFull E).det := (isUnit_iff_isUnit_det _).1 hPD.isUnit
  have hTdet : IsUnit T.det := by
    have h : IsUnit (T * T).det := by
      rw [hTT]
      exact isUnit_nonsing_inv_det _ hEdet
    rw [det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  set x : BlockCoord d → ℝ := Sum.elim b.1 b.2 with hx
  set y : BlockCoord d → ℝ := T⁻¹ *ᵥ x with hy
  have hxy : T *ᵥ y = x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ hTdet, one_mulVec]
  have hmove : ∀ w : BlockCoord d → ℝ, x ⬝ᵥ w = y ⬝ᵥ (T *ᵥ w) := by
    intro w
    rw [← hxy, dotProduct_mulVec y, ← mulVec_transpose, hTsymm]
  have hE' : y ⬝ᵥ y = blockForm E b := by
    have h1 : blockFull E = T⁻¹ * T⁻¹ := by
      rw [← Matrix.mul_inv_rev, hTT, nonsing_inv_nonsing_inv _ hEdet]
    have h2 : (T⁻¹)ᵀ = T⁻¹ := by rw [transpose_nonsing_inv, hTsymm]
    rw [FiniteResponse.blockForm_eq_dotProduct, ← hx, h1, ← mulVec_mulVec, ← hy,
      dotProduct_mulVec x, ← mulVec_transpose, h2, ← hy]
  have hA : blockForm A b = y ⬝ᵥ ((T * blockFull A * T) *ᵥ y) := by
    rw [FiniteResponse.blockForm_eq_dotProduct, ← hx, hmove, ← mulVec_mulVec, ← mulVec_mulVec,
      hxy]
  rw [hA, ← hE']
  exact FiniteResponse.dotProduct_mulVec_le_norm _ _

end HDHC
