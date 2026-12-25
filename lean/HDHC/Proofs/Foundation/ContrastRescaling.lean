module

public import HDHC.Statements.Foundation.ContrastRescaling
public import HDHC.Defs.SanityLinear

/-!
# Proof of `HDHC.ContrastRescaling.Stmt`: the contrasts are invariant under the change of units

From the form identity the blocks of `E'` are read off; then `skewShift E' H' = t · skewShift E (H +
t⁻¹ H')`, and `H' ↦ H + t⁻¹ H'` is a bijection of the skew matrices.
-/

public section

open Matrix
open scoped Pointwise MatrixOrder

namespace HDHC

namespace F1

variable {d : ℕ}

/-- The lower right block of a symmetric block matrix is symmetric, and the lower left block is the
transpose of the upper right one. -/
private theorem blocks_transpose {E : BlockMat d} (hE : IsSymmetricBlockMat E) :
    E.lowerRightᵀ = E.lowerRight ∧ E.upperLeftᵀ = E.upperLeft ∧ E.upperRightᵀ = E.lowerLeft := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; exact hE (Sum.inr j) (Sum.inr i)
  · ext i j; exact hE (Sum.inl j) (Sum.inl i)
  · ext i j; exact hE (Sum.inl j) (Sum.inr i)

private theorem blockForm_expand (E : BlockMat d) (p q : Vec d) :
    blockForm E (p, q) = p ⬝ᵥ (E.upperLeft *ᵥ p) + p ⬝ᵥ (E.upperRight *ᵥ q) +
      (q ⬝ᵥ (E.lowerLeft *ᵥ p) + q ⬝ᵥ (E.lowerRight *ᵥ q)) := by
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
    dotProduct_add]

/-- The block matrix of the form `(p, q) ↦ t E[(p, t⁻¹ q + H p)]`. -/
noncomputable def rescaleBlock (t : ℝ) (H : Mat d) (E : BlockMat d) : BlockMat d where
  upperLeft := t • (E.upperLeft + E.upperRight * H + Hᵀ * E.lowerLeft + Hᵀ * E.lowerRight * H)
  upperRight := E.upperRight + Hᵀ * E.lowerRight
  lowerLeft := E.lowerLeft + E.lowerRight * H
  lowerRight := t⁻¹ • E.lowerRight

theorem blockForm_rescaleBlock {t : ℝ} (ht : t ≠ 0) (H : Mat d) (E : BlockMat d) (p q : Vec d) :
    blockForm (rescaleBlock t H E) (p, q) =
      t * blockForm E (p, t⁻¹ • q + matVecMul H p) := by
  have hT : ∀ (M : Mat d) (x y : Vec d), x ⬝ᵥ (Hᵀ *ᵥ (M *ᵥ y)) = (H *ᵥ x) ⬝ᵥ (M *ᵥ y) :=
    fun M x y => (vecDot_mulVec_left H x (M *ᵥ y)).symm
  simp only [blockForm_expand, rescaleBlock, matVecMul_eq_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hT]
  field_simp
  ring

/-- A symmetric block matrix is determined by its form. -/
theorem eq_of_blockForm_eq {A B : BlockMat d} (hA : IsSymmetricBlockMat A)
    (hB : IsSymmetricBlockMat B) (h : ∀ b, blockForm A b = blockForm B b) : A = B := by
  obtain ⟨hD, hU, hC⟩ := blocks_transpose hA
  obtain ⟨hD', hU', hC'⟩ := blocks_transpose hB
  have symm_eq : ∀ M N : Mat d, Mᵀ = M → Nᵀ = N →
      (∀ x : Vec d, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) → M = N := by
    intro M N hM hN hq
    ext i j
    have hMs : M j i = M i j := congrFun (congrFun hM i) j
    have hNs : N j i = N i j := congrFun (congrFun hN i) j
    have h1 := hq (Pi.single i 1 + Pi.single j 1)
    have h2 := hq (Pi.single i 1)
    have h3 := hq (Pi.single j 1)
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
      Matrix.mulVec_single_one, Matrix.col_apply] at h1 h2 h3
    linarith
  have h1 : A.upperLeft = B.upperLeft := by
    refine symm_eq _ _ hU hU' fun x => ?_
    simpa [blockForm_expand] using h (x, 0)
  have h2 : A.lowerRight = B.lowerRight := by
    refine symm_eq _ _ hD hD' fun x => ?_
    simpa [blockForm_expand] using h (0, x)
  have h3 : A.upperRight = B.upperRight := by
    ext i j
    have h4 := h (Pi.single i 1, Pi.single j 1)
    have hAs : A.lowerLeft j i = A.upperRight i j := (congrFun (congrFun hC j) i).symm
    have hBs : B.lowerLeft j i = B.upperRight i j := (congrFun (congrFun hC' j) i).symm
    simp only [blockForm_expand, h1, h2, single_one_dotProduct, Matrix.mulVec_single_one,
      Matrix.col_apply] at h4
    linarith
  exact BlockMat.ext h1 h3 (by rw [← hC, ← hC', h3]) h2

theorem isSymmetric_rescaleBlock (t : ℝ) (H : Mat d) {E : BlockMat d}
    (hE : IsSymmetricBlockMat E) : IsSymmetricBlockMat (rescaleBlock t H E) := by
  obtain ⟨hD, hU, hC⟩ := blocks_transpose hE
  have hC2 : E.lowerLeftᵀ = E.upperRight := by rw [← hC, Matrix.transpose_transpose]
  have h1 : (rescaleBlock t H E).upperLeftᵀ = (rescaleBlock t H E).upperLeft := by
    simp only [rescaleBlock, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD, hU, hC, hC2, Matrix.mul_assoc]
    congr 1
    abel
  have h2 : (rescaleBlock t H E).lowerRightᵀ = (rescaleBlock t H E).lowerRight := by
    simp only [rescaleBlock, Matrix.transpose_smul, hD]
  have h3 : (rescaleBlock t H E).upperRightᵀ = (rescaleBlock t H E).lowerLeft := by
    simp only [rescaleBlock, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD, hC]
  rintro (i | i) (j | j)
  · exact congrFun (congrFun h1 j) i
  · exact congrFun (congrFun h3 j) i
  · exact (congrFun (congrFun h3 i) j).symm
  · exact congrFun (congrFun h2 j) i

theorem posDef_rescaleBlock {t : ℝ} (ht : 0 < t) (H : Mat d) {E : BlockMat d}
    (hE : BlockPosDef E) : BlockPosDef (rescaleBlock t H E) := by
  rintro ⟨p, q⟩ hb
  rw [blockForm_rescaleBlock ht.ne']
  refine mul_pos ht (hE _ fun h => hb ?_)
  have h1 : p = 0 := congrArg Prod.fst h
  have h2 : t⁻¹ • q + matVecMul H p = 0 := congrArg Prod.snd h
  rw [h1, matVecMul_eq_mulVec, Matrix.mulVec_zero, add_zero,
    smul_eq_zero_iff_right (inv_ne_zero ht.ne')] at h2
  rw [h1, h2, Prod.mk_zero_zero]

private theorem schurM_rescaleBlock {t : ℝ} (ht : t ≠ 0) (H : Mat d) {E : BlockMat d}
    (hN : IsUnit E.lowerRight.det) : schurM (rescaleBlock t H E) = t • (schurM E - H) := by
  have h : (t⁻¹ • E.lowerRight)⁻¹ = t • E.lowerRight⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul,
      Matrix.mul_nonsing_inv _ hN]
  simp only [schurM, rescaleBlock, h, Matrix.smul_mul, Matrix.mul_add, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hN, Matrix.one_mul]
  module

private theorem skewShift_rescaleBlock {t : ℝ} (ht : t ≠ 0) (H H' : Mat d) {E : BlockMat d}
    (hE : IsSymmetricBlockMat E) (hN : IsUnit E.lowerRight.det) :
    skewShift (rescaleBlock t H E) H' = t • skewShift E (H + t⁻¹ • H') := by
  obtain ⟨hD, _, hC⟩ := blocks_transpose hE
  have hLL : E.lowerLeft = -(E.lowerRight * schurM E) := by
    rw [schurM, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv_cancel_left _ _ hN]
  have hUR : E.upperRight = -((schurM E)ᵀ * E.lowerRight) := by
    have h := congrArg Matrix.transpose hC
    rw [Matrix.transpose_transpose] at h
    rw [h, hLL, Matrix.transpose_neg, Matrix.transpose_mul, hD]
  have hM : H' = t • (t⁻¹ • H') := (smul_inv_smul₀ ht H').symm
  set K : Mat d := t⁻¹ • H' with hK
  have hsub : t • (schurM E - H) - H' = t • (schurM E - (H + K)) := by
    rw [hM]; module
  have hB : schurB (rescaleBlock t H E) = t • schurB E := by
    rw [schurB, schurM_rescaleBlock ht H hN]
    change t • (E.upperLeft + E.upperRight * H + Hᵀ * E.lowerLeft + Hᵀ * E.lowerRight * H) -
      (t • (schurM E - H))ᵀ * (t⁻¹ • E.lowerRight) * (t • (schurM E - H)) = t • schurB E
    rw [schurB, hUR, hLL]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel_left₀ ht]
    rw [← smul_sub]
    congr 1
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
    abel
  rw [skewShift, hB, schurM_rescaleBlock ht H hN, hsub, skewShift, smul_add]
  congr 1
  simp only [rescaleBlock, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp

private theorem opNorm_smul {c : ℝ} (hc : 0 ≤ c) (A : Mat d) : opNorm (c • A) = c * opNorm A := by
  rw [opNorm, opNorm, map_smul, norm_smul, Real.norm_of_nonneg hc]

private theorem psdSqrt_smul {c : ℝ} (hc : 0 ≤ c) {A : Mat d} (hA : A.PosSemidef) :
    psdSqrt (c • A) = √c • psdSqrt A := by
  refine CFC.sqrt_unique ?_ ((psdSqrt_posSemidef A).smul (Real.sqrt_nonneg c)).nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc, psdSqrt_mul_self hA]

private theorem isSkew_shift {H K : Mat d} (hH : IsSkewMat H) (hK : IsSkewMat K) (c : ℝ) :
    IsSkewMat (H + c • K) := by
  unfold IsSkewMat at *
  rw [Matrix.transpose_add, Matrix.transpose_smul, hH, hK, smul_neg, neg_add]

/-- The values `f (skewShift E' H')` over skew `H'` are `t` times those of `E`. -/
private theorem setOf_skew_rescale {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H)
    {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hN : IsUnit E.lowerRight.det)
    (f g : Mat d → ℝ) (c : ℝ) (hfg : ∀ S, f (t • S) = c * g S) :
    {s : ℝ | ∃ H' : Mat d, IsSkewMat H' ∧ s = f (skewShift (rescaleBlock t H E) H')} =
      c • {s : ℝ | ∃ K : Mat d, IsSkewMat K ∧ s = g (skewShift E K)} := by
  ext s
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨H', hH', rfl⟩
    refine ⟨_, ⟨H + t⁻¹ • H', isSkew_shift hH hH' _, rfl⟩, ?_⟩
    rw [skewShift_rescaleBlock ht.ne' H H' hE hN, hfg, smul_eq_mul]
  · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    have h1 : IsSkewMat (t • (K - H)) := by
      unfold IsSkewMat at *
      rw [Matrix.transpose_smul, Matrix.transpose_sub, hK, hH, ← smul_neg, neg_sub,
        neg_sub_neg]
    have h2 : H + t⁻¹ • t • (K - H) = K := by
      rw [inv_smul_smul₀ ht.ne', add_sub_cancel]
    refine ⟨t • (K - H), h1, ?_⟩
    rw [skewShift_rescaleBlock ht.ne' H _ hE hN, h2, hfg, smul_eq_mul]

theorem referenceContrast_rescaleBlock {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H)
    {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    referenceContrast (rescaleBlock t H E) = referenceContrast E := by
  have hN : IsUnit E.lowerRight.det := (posDef_lowerRight hE hpos).det_pos.ne'.isUnit
  have h : referenceLambda (rescaleBlock t H E) = t * referenceLambda E := by
    rw [referenceLambda, setOf_skew_rescale ht hH hE hN opNorm opNorm t
      (fun S => opNorm_smul ht.le S), Real.sInf_smul_of_nonneg ht.le, smul_eq_mul, referenceLambda]
  have h' : opNorm (rescaleBlock t H E).lowerRight = t⁻¹ * opNorm E.lowerRight :=
    opNorm_smul (inv_nonneg.2 ht.le) _
  rw [referenceContrast, referenceContrast, h, h']
  field_simp

theorem blockContrast_rescaleBlock {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H)
    {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    blockContrast (rescaleBlock t H E) = blockContrast E := by
  have hP := posDef_lowerRight hE hpos
  have hN : IsUnit E.lowerRight.det := hP.det_pos.ne'.isUnit
  have hsq : psdSqrt (rescaleBlock t H E).lowerRight = √t⁻¹ • psdSqrt E.lowerRight :=
    psdSqrt_smul (inv_nonneg.2 ht.le) hP.posSemidef
  have hfg : ∀ S : Mat d,
      opNorm (psdSqrt (rescaleBlock t H E).lowerRight * (t • S) *
        psdSqrt (rescaleBlock t H E).lowerRight) =
      1 * opNorm (psdSqrt E.lowerRight * S * psdSqrt E.lowerRight) := by
    intro S
    have hc : √t⁻¹ * (t * √t⁻¹) = 1 := by
      rw [mul_left_comm, Real.mul_self_sqrt (inv_nonneg.2 ht.le), mul_inv_cancel₀ ht.ne']
    rw [one_mul, hsq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
  rw [blockContrast, blockContrast, setOf_skew_rescale ht hH hE hN
    (fun S => opNorm (psdSqrt (rescaleBlock t H E).lowerRight * S *
      psdSqrt (rescaleBlock t H E).lowerRight))
    (fun S => opNorm (psdSqrt E.lowerRight * S * psdSqrt E.lowerRight)) 1 hfg, one_smul]

end F1

theorem ContrastRescaling.proof : ContrastRescaling.Stmt := by
  intro d _ E E' t H ht hH hE hpos hE' hform
  have h : E' = F1.rescaleBlock t H E := by
    refine F1.eq_of_blockForm_eq hE' (F1.isSymmetric_rescaleBlock t H hE) ?_
    rintro ⟨p, q⟩
    rw [hform, F1.blockForm_rescaleBlock ht.ne']
  subst h
  exact ⟨F1.posDef_rescaleBlock ht H hpos, F1.blockContrast_rescaleBlock ht hH hE hpos,
    F1.referenceContrast_rescaleBlock ht hH hE hpos⟩

end HDHC
