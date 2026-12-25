module

public import HDHC.Statements.Foundation.PairMatrixSwap
public import HDHC.Defs.SanityLinear
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proof of `HDHC.PairMatrixSwap.Stmt`: `𝓜 𝕁 𝓜 = 𝕁`

With `y = s⁻¹ (j - k g)` one has `𝓜 (g, j) = (s g + k y, y)` and `𝓜 (y, s g + k y) = (j, g)`. The
inequality is Cauchy-Schwarz for the form of `𝓜`.
-/

public section

open Matrix

namespace HDHC

namespace F1

variable {d : ℕ}

private theorem symmPart_transpose (A : Mat d) : (symmPart A)ᵀ = symmPart A := by
  ext i j
  simp only [Matrix.transpose_apply, symmPart, add_comm]

private theorem skewPart_transpose (A : Mat d) : (skewPart A)ᵀ = -skewPart A := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPart]
  ring

private theorem posDef_symmPart {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 →
    0 < vecDot ξ (matVecMul A ξ)) : (symmPart A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, symmPart_transpose]
  have h : symmPart A = (2 : ℝ)⁻¹ • (A + Aᵀ) := by
    ext i j
    simp only [symmPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have h2 : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [← vecDot_mulVec_left, dotProduct_comm]
  rw [star_trivial, h, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h2,
    smul_eq_mul]
  have h3 : 0 < x ⬝ᵥ (A *ᵥ x) := hA x hx
  linarith

/-- The algebra of `𝓜` for a matrix with positive definite symmetric part. -/
theorem pairMatrix_algebra {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 →
    0 < vecDot ξ (matVecMul A ξ)) :
    (∀ X Y : BlockVec d, blockVecDot X (pairImage A Y) = pairBilin A X Y) ∧
    (∀ X Y : BlockVec d, pairBilin A X Y = pairBilin A Y X) ∧
    (∀ X : BlockVec d, pairImage A (swapPair (pairImage A X)) = swapPair X) ∧
    (∀ X : BlockVec d, 0 ≤ pairEnergy A X) ∧
    (∀ (X Z : BlockVec d), pairBilin A X Z ^ 2 ≤ pairEnergy A X * pairEnergy A Z) := by
  have hP := posDef_symmPart hA
  have hdet : IsUnit (symmPart A).det := hP.det_pos.ne'.isUnit
  have hs := symmPart_transpose A
  have hk := skewPart_transpose A
  have hsi : ((symmPart A)⁻¹)ᵀ = (symmPart A)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
  have hsymm : ∀ (M : Mat d), Mᵀ = M → ∀ x y : Vec d, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro M hM x y
    rw [dotProduct_comm y, vecDot_mulVec_left, hM]
  have hM1 : ∀ X Y : BlockVec d, blockVecDot X (pairImage A Y) = pairBilin A X Y := by
    intro X Y
    simp only [blockVecDot, pairImage, pairBilin, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
    set y := (symmPart A)⁻¹ *ᵥ (Y.2 - skewPart A *ᵥ Y.1) with hy
    have h : (skewPart A *ᵥ X.1) ⬝ᵥ y = -(X.1 ⬝ᵥ (skewPart A *ᵥ y)) := by
      rw [vecDot_mulVec_left, hk, Matrix.neg_mulVec, dotProduct_neg]
    rw [dotProduct_add, sub_dotProduct, h]
    ring
  have hcomm : ∀ X Y : BlockVec d, pairBilin A X Y = pairBilin A Y X := by
    intro X Y
    simp only [pairBilin, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
    rw [hsymm _ hs, hsymm _ hsi]
  have hnn : ∀ X : BlockVec d, 0 ≤ pairEnergy A X := by
    intro X
    have h1 := hP.posSemidef.dotProduct_mulVec_nonneg X.1
    have h2 := hP.inv.posSemidef.dotProduct_mulVec_nonneg (X.2 - skewPart A *ᵥ X.1)
    rw [star_trivial] at h1 h2
    exact add_nonneg h1 h2
  refine ⟨hM1, hcomm, fun X => ?_, hnn, fun X Z => ?_⟩
  · simp only [pairImage, swapPair, matVecMul_eq_mulVec, add_sub_cancel_right,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, sub_add_cancel]
  · have h : ∀ c : ℝ, 0 ≤ pairEnergy A Z * (c * c) + 2 * pairBilin A X Z * c + pairEnergy A X := by
      intro c
      have e : pairEnergy A (X + c • Z) =
          pairEnergy A Z * (c * c) + 2 * pairBilin A X Z * c + pairEnergy A X := by
        change pairBilin A (X + c • Z) (X + c • Z) =
          pairBilin A Z Z * (c * c) + 2 * pairBilin A X Z * c + pairBilin A X X
        have hadd : ∀ U V W : BlockVec d,
            pairBilin A (U + V) W = pairBilin A U W + pairBilin A V W := by
          intro U V W
          simp only [pairBilin, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Prod.fst_add,
            Prod.snd_add, Matrix.mulVec_add, add_sub_add_comm, add_dotProduct]
          ring
        have hsmul : ∀ (c : ℝ) (U W : BlockVec d),
            pairBilin A (c • U) W = c * pairBilin A U W := by
          intro c U W
          simp only [pairBilin, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Prod.smul_fst,
            Prod.smul_snd, Matrix.mulVec_smul, ← smul_sub, smul_dotProduct, smul_eq_mul]
          ring
        rw [hadd, hsmul, hcomm X, hcomm Z, hadd, hadd, hsmul, hsmul, hcomm Z X]
        ring
      exact e ▸ hnn _
    have hd := discrim_le_zero h
    rw [discrim] at hd
    nlinarith only [hd]

end F1

theorem PairMatrixSwap.proof : PairMatrixSwap.Stmt := by
  intro d A hA X Y
  obtain ⟨hM, hcomm, hMJM, hnn, hCS⟩ := F1.pairMatrix_algebra hA
  have hJ : ∀ U V : BlockVec d, blockVecDot (swapPair U) (swapPair V) = blockVecDot V U := by
    intro U V
    simp only [blockVecDot, swapPair, vecDot_eq_dotProduct]
    rw [add_comm, dotProduct_comm U.1, dotProduct_comm U.2]
  have hE : ∀ U : BlockVec d,
      pairEnergy A (swapPair (pairImage A U)) = pairEnergy A U := by
    intro U
    change pairBilin A (swapPair (pairImage A U)) (swapPair (pairImage A U)) = pairBilin A U U
    rw [← hM, hMJM, hJ, hM]
  refine ⟨hM X Y, hcomm X Y, rfl, hMJM X, hE X, ?_⟩
  have h := hCS X (swapPair (pairImage A Y))
  rwa [← hM, hMJM, hE] at h

end HDHC
