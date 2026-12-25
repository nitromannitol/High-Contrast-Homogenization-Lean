module

public import HDHC.Defs.Linear

/-!
# Checks of the linear algebra behind (1.3)

The block form is the one of the paper, the operator norms in (1.3) are the least scalars in
the corresponding inequalities between quadratic forms, and the identity matrix has both contrasts
equal to one.
-/

@[expose] public section

namespace HDHC

open Matrix

variable {d : ℕ}

theorem vecDot_eq_dotProduct (x y : Vec d) : vecDot x y = x ⬝ᵥ y := rfl

theorem matVecMul_eq_mulVec (A : Mat d) (x : Vec d) : matVecMul A x = A *ᵥ x := rfl

theorem vecNormSq_nonneg (x : Vec d) : 0 ≤ vecNormSq x := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem vecDot_mulVec_left (A : Mat d) (x y : Vec d) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

section
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem psdSqrt_mul_self {A : Mat d} (hA : A.PosSemidef) : psdSqrt A * psdSqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

theorem psdSqrt_posSemidef (A : Mat d) : (psdSqrt A).PosSemidef :=
  (CFC.sqrt_nonneg A).posSemidef

theorem psdSqrt_transpose (A : Mat d) : (psdSqrt A)ᵀ = psdSqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (psdSqrt_posSemidef A).isHermitian

end

theorem opNorm_nonneg (A : Mat d) : 0 ≤ opNorm A := norm_nonneg _

theorem norm_toLp_sq (x : Vec d) : ‖WithLp.toLp 2 x‖ ^ 2 = vecNormSq x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecNormSq, vecDot, sq]

/-- The form of a symmetric matrix is the one of the paper: `E[(p, q)] = p · B p + (q - M p) · N⁻¹
(q - M p)`. -/
theorem blockForm_eq_schur {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hN : IsUnit E.lowerRight.det) (p q : Vec d) :
    blockForm E (p, q) = vecDot p (matVecMul (schurB E) p) +
      vecDot (q - matVecMul (schurM E) p)
        (matVecMul E.lowerRight (q - matVecMul (schurM E) p)) := by
  have hUR : E.upperRight = E.lowerLeftᵀ := by
    ext i j; exact hE (Sum.inl i) (Sum.inr j)
  have hD : E.lowerRightᵀ = E.lowerRight := by
    ext i j; exact hE (Sum.inr j) (Sum.inr i)
  have hDM : E.lowerRight * schurM E = -E.lowerLeft := by
    rw [schurM, Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left _ _ hN]
  have hMD : (schurM E)ᵀ * E.lowerRight = -E.upperRight := by
    rw [hUR, ← Matrix.transpose_neg, ← hDM, Matrix.transpose_mul, hD]
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
    schurB, Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    dotProduct_add, Matrix.mulVec_mulVec, hDM, hMD]
  have h1 : (schurM E *ᵥ p) ⬝ᵥ (E.lowerRight *ᵥ q) = -(p ⬝ᵥ (E.upperRight *ᵥ q)) := by
    rw [vecDot_mulVec_left, Matrix.mulVec_mulVec, hMD, Matrix.neg_mulVec, dotProduct_neg]
  have h2 : (schurM E *ᵥ p) ⬝ᵥ (-E.lowerLeft *ᵥ p)
      = -(p ⬝ᵥ ((E.upperRight * schurM E) *ᵥ p)) := by
    rw [vecDot_mulVec_left, Matrix.mulVec_mulVec, ← hDM, ← Matrix.mul_assoc, hMD,
      Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg]
  rw [h1, h2, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg]
  ring

/-- For a positive semidefinite matrix the operator norm is the least scalar `t ≥ 0` with
`x · A x ≤ t |x|²` for all `x`. -/
theorem opNorm_le_iff {A : Mat d} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    opNorm A ≤ t ↔ ∀ x : Vec d, vecDot x (matVecMul A x) ≤ t * vecNormSq x := by
  constructor
  · intro h x
    have h1 := real_inner_le_norm (WithLp.toLp 2 x)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (WithLp.toLp 2 x))
    rw [Matrix.inner_toEuclideanCLM] at h1
    have h2 := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_of_opNorm_le h
      (WithLp.toLp 2 x)
    calc vecDot x (matVecMul A x) ≤ _ := h1
      _ ≤ ‖WithLp.toLp 2 x‖ * (t * ‖WithLp.toLp 2 x‖) := by gcongr
      _ = t * vecNormSq x := by rw [← norm_toLp_sq]; ring
  · intro h
    obtain ⟨Z, rfl⟩ : ∃ Z : Mat d, A = Zᴴ * Z := ⟨psdSqrt A, by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, psdSqrt_transpose, psdSqrt_mul_self hA]⟩
    have hZ : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Z‖ ≤ √t := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg t) fun x => ?_
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt ht]
      have h1 := h x.ofLp
      rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_transpose,
        dotProduct_comm, ← Matrix.dotProduct_mulVec] at h1
      calc _ = vecNormSq (Z *ᵥ x.ofLp) := norm_toLp_sq _
        _ ≤ t * vecNormSq x.ofLp := h1
        _ = _ := by rw [← norm_toLp_sq]
    open scoped Matrix.Norms.L2Operator in
    calc opNorm (Zᴴ * Z) = ‖Z‖ * ‖Z‖ := Matrix.l2_opNorm_conjTranspose_mul_self Z
      _ ≤ √t * √t := mul_le_mul hZ hZ (norm_nonneg _) (Real.sqrt_nonneg t)
      _ = t := Real.mul_self_sqrt ht

/-- An infimum of nonnegative numbers is the infimum of their upper bounds. -/
theorem sInf_skew_eq {f : Mat d → ℝ} (hf : ∀ H, 0 ≤ f H) :
    sInf {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧ t = f H} =
      sInf {t : ℝ | 0 ≤ t ∧ ∃ H : Mat d, IsSkewMat H ∧ f H ≤ t} := by
  have h0 : IsSkewMat (0 : Mat d) := by simp [IsSkewMat]
  apply le_antisymm
  · refine le_csInf ⟨f 0, hf 0, 0, h0, le_rfl⟩ ?_
    rintro t ⟨_, H, hH, hle⟩
    have hb : BddBelow {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧ t = f H} :=
      ⟨0, by rintro _ ⟨H, _, rfl⟩; exact hf H⟩
    exact (csInf_le hb ⟨H, hH, rfl⟩).trans hle
  · refine le_csInf ⟨f 0, 0, h0, rfl⟩ ?_
    rintro t ⟨H, hH, rfl⟩
    exact csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hf H, H, hH, le_rfl⟩

theorem blockContrast_nonneg (E : BlockMat d) : 0 ≤ blockContrast E :=
  Real.sInf_nonneg (by rintro _ ⟨H, _, rfl⟩; exact opNorm_nonneg _)

theorem referenceLambda_nonneg (E : BlockMat d) : 0 ≤ referenceLambda E :=
  Real.sInf_nonneg (by rintro _ ⟨H, _, rfl⟩; exact opNorm_nonneg _)

theorem referenceContrast_nonneg (E : BlockMat d) : 0 ≤ referenceContrast E :=
  mul_nonneg (referenceLambda_nonneg E) (opNorm_nonneg _)

section PosDef

variable {E : BlockMat d}

theorem posDef_lowerRight (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    E.lowerRight.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j; exact hE (Sum.inr j) (Sum.inr i)
  · have h := hpos (0, x) (by simpa using hx)
    simpa [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec] using h

theorem posDef_schurB (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    (schurB E).PosDef := by
  have hN := posDef_lowerRight hE hpos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · have h1 : E.upperLeftᵀ = E.upperLeft := by ext i j; exact hE (Sum.inl j) (Sum.inl i)
    have h2 : E.lowerRightᵀ = E.lowerRight := by ext i j; exact hE (Sum.inr j) (Sum.inr i)
    simp [Matrix.IsHermitian, schurB, h1, h2, Matrix.mul_assoc]
  · have h := hpos (x, matVecMul (schurM E) x) (by simp [hx])
    rw [blockForm_eq_schur hE hN.det_pos.ne'.isUnit] at h
    simpa [vecDot_eq_dotProduct, matVecMul_eq_mulVec] using h

theorem posSemidef_skewShift (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) (H : Mat d) :
    (skewShift E H).PosSemidef := by
  have h := (posDef_lowerRight hE hpos).posSemidef.conjTranspose_mul_mul_same (schurM E - H)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact (posDef_schurB hE hpos).posSemidef.add h

/-- `Λ₀` is the least `t ≥ 0` with `B₀ + (M₀ - H)ᵀ N₀⁻¹ (M₀ - H) ≤ t I` for a skew `H`. -/
theorem referenceLambda_eq_loewner (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    referenceLambda E = sInf {t : ℝ | 0 ≤ t ∧ ∃ H : Mat d, IsSkewMat H ∧
      ∀ x : Vec d, vecDot x (matVecMul (skewShift E H) x) ≤ t * vecNormSq x} := by
  rw [referenceLambda, sInf_skew_eq fun H => opNorm_nonneg _]
  congr 1
  ext t
  refine and_congr_right fun ht => exists_congr fun H => and_congr_right fun _ => ?_
  exact opNorm_le_iff (posSemidef_skewShift hE hpos H) ht

/-- The contrast is the least `t ≥ 0` with `B + (M - H)ᵀ N⁻¹ (M - H) ≤ t N` for a skew `H`. -/
theorem blockContrast_eq_loewner (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    blockContrast E = sInf {t : ℝ | 0 ≤ t ∧ ∃ H : Mat d, IsSkewMat H ∧
      ∀ x : Vec d, vecDot x (matVecMul (skewShift E H) x) ≤
        t * vecDot x (matVecMul E.lowerRight⁻¹ x)} := by
  rw [blockContrast, sInf_skew_eq fun H => opNorm_nonneg _]
  congr 1
  ext t
  refine and_congr_right fun ht => exists_congr fun H => and_congr_right fun _ => ?_
  have hD := posDef_lowerRight hE hpos
  set R := psdSqrt E.lowerRight with hR
  have hRR : R * R = E.lowerRight := psdSqrt_mul_self hD.posSemidef
  have hRT : Rᵀ = R := psdSqrt_transpose _
  have hdet : IsUnit R.det := by
    have h : R.det * R.det = E.lowerRight.det := by rw [← Matrix.det_mul, hRR]
    exact (left_ne_zero_of_mul (h ▸ hD.det_pos.ne')).isUnit
  have hps : (R * skewShift E H * R).PosSemidef := by
    have h := (posSemidef_skewShift hE hpos H).conjTranspose_mul_mul_same R
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRT] at h
  rw [opNorm_le_iff hps ht]
  have hinv : R * E.lowerRight⁻¹ * R = 1 := by
    rw [← hRR, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]
  have key : ∀ (A : Mat d) (x : Vec d),
      vecDot x (matVecMul (R * A * R) x) = vecDot (R *ᵥ x) (matVecMul A (R *ᵥ x)) := by
    intro A x
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
    rw [vecDot_mulVec_left, hRT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hone : ∀ x : Vec d, vecNormSq x =
      vecDot (R *ᵥ x) (matVecMul E.lowerRight⁻¹ (R *ᵥ x)) := by
    intro x
    rw [← key, hinv, matVecMul_eq_mulVec, Matrix.one_mulVec, vecNormSq]
  constructor
  · intro h x
    have h1 := h (R⁻¹ *ᵥ x)
    rwa [key, hone, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec] at h1
  · intro h x
    rw [key, hone]
    exact h _

end PosDef

/-! ## The identity matrix -/

/-- The identity of `ℝ^{2d}`. -/
def blockOne (d : ℕ) : BlockMat d := ⟨1, 0, 0, 1⟩

theorem blockForm_blockOne (b : BlockVec d) :
    blockForm (blockOne d) b = vecNormSq b.1 + vecNormSq b.2 := by
  simp [blockForm, blockOne, blockVecDot, blockMatVecMul, matVecMul_eq_mulVec, vecNormSq]

theorem vecNormSq_eq_zero {x : Vec d} : vecNormSq x = 0 ↔ x = 0 := by
  rw [vecNormSq, vecDot_eq_dotProduct, dotProduct_self_eq_zero]

theorem isSymmetric_blockOne : IsSymmetricBlockMat (blockOne d) := by
  rintro (i | i) (j | j) <;> simp [blockMatEntry, blockOne, Matrix.one_apply, eq_comm]

theorem blockPosDef_blockOne : BlockPosDef (blockOne d) := by
  intro b hb
  rw [blockForm_blockOne]
  have h1 := vecNormSq_nonneg b.1
  have h2 := vecNormSq_nonneg b.2
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun h => hb ?_
  exact Prod.ext (vecNormSq_eq_zero.1 (by linarith)) (vecNormSq_eq_zero.1 (by linarith))

theorem skewShift_blockOne (H : Mat d) : skewShift (blockOne d) H = 1 + Hᵀ * H := by
  simp [skewShift, schurB, schurM, blockOne]

theorem loewner_one_isLeast [NeZero d] :
    sInf {t : ℝ | 0 ≤ t ∧ ∃ H : Mat d, IsSkewMat H ∧
      ∀ x : Vec d, vecDot x (matVecMul (skewShift (blockOne d) H) x) ≤ t * vecNormSq x} = 1 := by
  refine IsLeast.csInf_eq ⟨⟨zero_le_one, 0, by simp [IsSkewMat], fun x => ?_⟩, ?_⟩
  · simp [skewShift_blockOne, matVecMul_eq_mulVec, vecNormSq]
  · rintro t ⟨_, H, _, h⟩
    have h1 := h (Pi.single (0 : Fin d) 1)
    rw [skewShift_blockOne, matVecMul_eq_mulVec, vecDot_eq_dotProduct, Matrix.add_mulVec,
      dotProduct_add, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← vecDot_mulVec_left] at h1
    have h2 := vecNormSq_nonneg (H *ᵥ (Pi.single (0 : Fin d) (1 : ℝ)))
    have h3 : vecNormSq (Pi.single (0 : Fin d) (1 : ℝ)) = 1 := by
      simp [vecNormSq, vecDot_eq_dotProduct]
    rw [vecNormSq, vecDot_eq_dotProduct] at h2 h3
    rw [vecNormSq, vecDot_eq_dotProduct, h3] at h1
    linarith

theorem blockContrast_blockOne [NeZero d] : blockContrast (blockOne d) = 1 := by
  rw [blockContrast_eq_loewner isSymmetric_blockOne blockPosDef_blockOne,
    ← loewner_one_isLeast (d := d)]
  simp [blockOne, matVecMul_eq_mulVec, vecNormSq]

theorem referenceContrast_blockOne [NeZero d] : referenceContrast (blockOne d) = 1 := by
  rw [referenceContrast, referenceLambda_eq_loewner isSymmetric_blockOne blockPosDef_blockOne,
    loewner_one_isLeast, one_mul]
  simp [blockOne, opNorm]

end HDHC
