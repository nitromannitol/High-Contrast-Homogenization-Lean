import HDHCAudit.Dictionary.Energy

/-!
# Dictionary: blocks and contrasts

A matrix on `ℝ^{2d}` of the vocabulary is a `HDHC.BlockMat` by its four blocks. For a positive
definite one the blocks `N`, `M`, `B` and the two contrasts are those of `HDHC`.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace HDHCAudit

variable {d : ℕ}

/-- The same matrix, carried by its four blocks. -/
def ofMat (A : BlockMat d) : HDHC.BlockMat d := HDHC.blockMatOf fun α β => A α β

/-- The same matrix, as one matrix on `ℝ^{2d}`. -/
def toMat (E : HDHC.BlockMat d) : BlockMat d := Matrix.of (HDHC.blockMatEntry E)

theorem ofMat_toMat (E : HDHC.BlockMat d) : ofMat (toMat E) = E := rfl

theorem blockMatEntry_ofMat (A : BlockMat d) (α β : Fin d ⊕ Fin d) :
    HDHC.blockMatEntry (ofMat A) α β = A α β :=
  HDHC.blockMatEntry_blockMatOf _ α β

theorem toMat_ofMat (A : BlockMat d) : toMat (ofMat A) = A := by
  ext α β
  exact blockMatEntry_ofMat A α β

theorem blockForm_ofMat (A : BlockMat d) (v : Fin d ⊕ Fin d → ℝ) :
    HDHC.blockForm (ofMat A) (toLoad v) = v ⬝ᵥ A *ᵥ v := by
  rw [blockForm_toLoad]
  change v ⬝ᵥ toMat (ofMat A) *ᵥ v = _
  rw [toMat_ofMat]

/-- Positive definiteness of one matrix is symmetry and positivity of the four blocks. -/
theorem posDef_iff (A : BlockMat d) :
    A.PosDef ↔ HDHC.IsSymmetricBlockMat (ofMat A) ∧ HDHC.BlockPosDef (ofMat A) := by
  have hload : ∀ b : HDHC.BlockVec d, toLoad (Sum.elim b.1 b.2) = b := fun _ => rfl
  have hzero : ∀ v : Fin d ⊕ Fin d → ℝ, toLoad v = 0 ↔ v = 0 := by
    intro v
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    funext α
    cases α with
    | inl i => exact congrFun (congrArg Prod.fst h) i
    | inr i => exact congrFun (congrArg Prod.snd h) i
  have hsymm : A.IsHermitian ↔ HDHC.IsSymmetricBlockMat (ofMat A) := by
    simp only [HDHC.IsSymmetricBlockMat, blockMatEntry_ofMat]
    exact ⟨fun h α β => by simpa using h.apply β α,
      fun h => Matrix.IsHermitian.ext fun α β => by simpa using h β α⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec, hsymm]
  refine and_congr_right fun _ => ⟨fun h b hb => ?_, fun h v hv => ?_⟩
  · rw [← hload b, blockForm_ofMat]
    have hv : Sum.elim b.1 b.2 ≠ 0 := fun h0 => hb (by rw [← hload b, (hzero _).2 h0])
    simpa using h hv
  · rw [star_trivial, ← blockForm_ofMat]
    exact h _ fun h0 => hv ((hzero v).1 h0)

/-- The block `N⁻¹` of a positive definite matrix is positive definite. -/
private theorem posDef_lowerRight {A : BlockMat d} (hA : A.PosDef) : (ofMat A).lowerRight.PosDef :=
  HDHC.posDef_lowerRight ((posDef_iff A).1 hA).1 ((posDef_iff A).1 hA).2

theorem inv_blockN {A : BlockMat d} (hA : A.PosDef) : (blockN A)⁻¹ = (ofMat A).lowerRight :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (posDef_lowerRight hA).isUnit)

theorem blockM_eq (A : BlockMat d) : blockM A = HDHC.schurM (ofMat A) := rfl

theorem blockB_eq {A : BlockMat d} (hA : A.PosDef) : blockB A = HDHC.schurB (ofMat A) := by
  have hD := posDef_lowerRight hA
  have hdet : IsUnit (ofMat A).lowerRight.det := (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit
  have hDt : (ofMat A).lowerRight.transpose = (ofMat A).lowerRight := by
    simpa using hD.isHermitian.eq
  have hC : (ofMat A).lowerLeft.transpose = (ofMat A).upperRight := by
    ext i j
    exact ((posDef_iff A).1 hA).1 (Sum.inr j) (Sum.inl i)
  change (ofMat A).upperLeft - (ofMat A).upperRight * (ofMat A).lowerRight⁻¹ *
    (ofMat A).lowerLeft = HDHC.schurB (ofMat A)
  rw [HDHC.schurB, HDHC.schurM, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hDt, hC, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc ((ofMat A).upperRight * _),
    Matrix.mul_nonsing_inv_cancel_left _ _ hdet]

theorem shifted_eq {A : BlockMat d} (hA : A.PosDef) (H : Mat d) :
    shifted A H = HDHC.skewShift (ofMat A) H := by
  rw [shifted, HDHC.skewShift, blockB_eq hA, inv_blockN hA, blockM_eq]

theorem refContrast_eq {A : BlockMat d} (hA : A.PosDef) :
    refContrast A = HDHC.referenceContrast (ofMat A) := by
  have h : lambdaRef A = HDHC.referenceLambda (ofMat A) := by
    refine congrArg sInf (Set.ext fun t => ?_)
    constructor
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H, hH, by simp only [shifted_eq hA]; rfl⟩
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H, hH, by simp only [shifted_eq hA]; rfl⟩
  rw [refContrast, HDHC.referenceContrast, h, inv_blockN hA]
  rfl

theorem contrast_eq {A : BlockMat d} (hA : A.PosDef) :
    contrast A = HDHC.blockContrast (ofMat A) := by
  refine congrArg sInf (Set.ext fun t => ?_)
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact ⟨H, hH, by simp only [shifted_eq hA, inv_blockN hA]; rfl⟩
  · rintro ⟨H, hH, rfl⟩
    exact ⟨H, hH, by simp only [shifted_eq hA, inv_blockN hA]; rfl⟩

end HDHCAudit
