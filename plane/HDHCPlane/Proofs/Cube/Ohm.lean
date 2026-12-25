import HDHC.Defs.SanityLinear
import HDHCPlane.Statements.Cube.Ohm

/-!
# Lemma `l:ohm`, proof

Proof of `HDHC.Plane.Ohm.Stmt`.

Write `U`, `P` for the upper left and lower right blocks of `E`. The two errors add to
`2 (p · U p + G p · P G p - 2 p · G p)`, and the square `(c P⁻¹ p - G p) · P (c P⁻¹ p - G p)`,
`c = 1 + δ/2`, gives `p · U p ≤ c² p · P⁻¹ p`. This is (1.3) with `H = 0`.
-/

namespace HDHC.Plane

open Matrix

/-- With `H = 0` the matrix of (1.3) is the upper left block. -/
private theorem skewShift_zero {d : ℕ} (E : BlockMat d) : skewShift E 0 = E.upperLeft := by
  simp only [skewShift, schurB, sub_zero, sub_add_cancel]

theorem Ohm.proof : Ohm.Stmt := by
  intro d E G δ hE hpos _ hδ h
  have hP := posDef_lowerRight hE hpos
  have hPdet : IsUnit E.lowerRight.det := hP.det_pos.ne'.isUnit
  have hPT : E.lowerRightᵀ = E.lowerRight := by
    ext i j; exact hE (Sum.inr j) (Sum.inr i)
  have hc : (0 : ℝ) ≤ 1 + δ / 2 := by linarith
  have key : ∀ x : Vec d, vecDot x (matVecMul (skewShift E 0) x) ≤
      (1 + δ / 2) ^ 2 * vecDot x (matVecMul E.lowerRight⁻¹ x) := by
    intro x
    have h1 := h x
    have h2 := hP.posSemidef.dotProduct_mulVec_nonneg
      ((1 + δ / 2) • (E.lowerRight⁻¹ *ᵥ x) - G *ᵥ x)
    have e1 : E.lowerRight *ᵥ (E.lowerRight⁻¹ *ᵥ x) = x := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hPdet, one_mulVec]
    have e2 : (E.lowerRight⁻¹ *ᵥ x) ⬝ᵥ (E.lowerRight *ᵥ (G *ᵥ x)) = x ⬝ᵥ (G *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPT, e1]
    simp only [star_trivial, mulVec_sub, mulVec_smul, e1, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, e2] at h2
    rw [dotProduct_comm (E.lowerRight⁻¹ *ᵥ x) x, dotProduct_comm (G *ᵥ x) x] at h2
    rw [skewShift_zero]
    simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
      mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg] at h1 ⊢
    nlinarith [h1, h2]
  rw [← Real.sqrt_sq hc]
  refine Real.sqrt_le_sqrt ?_
  rw [blockContrast_eq_loewner hE hpos]
  exact csInf_le ⟨0, fun t ht => ht.1⟩ ⟨sq_nonneg _, 0, by simp [IsSkewMat], key⟩

end HDHC.Plane
