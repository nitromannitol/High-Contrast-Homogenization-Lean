module

public import HDHC.Defs.SanityLinear

/-!
# The quantity minimized in the contrast

Helpers for `ContrastMinimizers.Stmt`, `ContrastFormula.Stmt`, `ContrastOrder.Stmt` and
`ContrastSelfDual.Stmt`: `‖N^{-1/2} [B + (M - H)ᵀ N⁻¹ (M - H)] N^{-1/2}‖ ≤ t` is the inequality
`E(x, H x) ≤ t x · N x` of forms, in the paper's `N`.
-/

public section

namespace HDHC

open Matrix

variable {d : ℕ}

/-- The quantity minimized in the third line of (1.3) at the skew matrix `H`. -/
@[expose] noncomputable def F4.skewQuot (E : BlockMat d) (H : Mat d) : ℝ :=
  opNorm (psdSqrt E.lowerRight * skewShift E H * psdSqrt E.lowerRight)

theorem F4.blockContrast_eq_sInf (E : BlockMat d) :
    blockContrast E = sInf {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧ t = F4.skewQuot E H} := rfl

theorem F4.skewQuot_nonneg (E : BlockMat d) (H : Mat d) : 0 ≤ F4.skewQuot E H :=
  opNorm_nonneg _

theorem F4.blockContrast_le_skewQuot (E : BlockMat d) {H : Mat d} (hH : IsSkewMat H) :
    blockContrast E ≤ F4.skewQuot E H :=
  csInf_le ⟨0, by rintro _ ⟨H, _, rfl⟩; exact F4.skewQuot_nonneg E H⟩ ⟨H, hH, rfl⟩

theorem F4.isSkewMat_zero : IsSkewMat (0 : Mat d) := by simp [IsSkewMat]

theorem F4.blockForm_zero_left (E : BlockMat d) (q : Vec d) :
    blockForm E (0, q) = vecDot q (matVecMul E.lowerRight q) := by
  simp [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec]

/-- `E(x, H x) = x · [B + (M - H)ᵀ N⁻¹ (M - H)] x`. -/
theorem F4.blockForm_skew {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E)
    (H : Mat d) (x : Vec d) :
    blockForm E (x, matVecMul H x) = vecDot x (matVecMul (skewShift E H) x) := by
  have hN := posDef_lowerRight hE hpos
  have e : matVecMul H x - matVecMul (schurM E) x = -((schurM E - H) *ᵥ x) := by
    simp only [matVecMul_eq_mulVec, Matrix.sub_mulVec]
    abel
  rw [blockForm_eq_schur hE hN.det_pos.ne'.isUnit, e]
  simp only [skewShift, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.add_mulVec,
    dotProduct_add, Matrix.mulVec_neg, neg_dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [vecDot_mulVec_left]

/-- The square root of a positive definite matrix: symmetric, invertible, with square `N`. -/
theorem F4.exists_sqrt {N : Mat d} (hN : N.PosDef) :
    psdSqrt N * psdSqrt N = N ∧ (psdSqrt N)ᵀ = psdSqrt N ∧ IsUnit (psdSqrt N).det := by
  have hRR := psdSqrt_mul_self hN.posSemidef
  refine ⟨hRR, psdSqrt_transpose _, ?_⟩
  have h : (psdSqrt N).det * (psdSqrt N).det = N.det := by rw [← Matrix.det_mul, hRR]
  exact (left_ne_zero_of_mul (h ▸ hN.det_pos.ne')).isUnit

/-- The norm in (1.3) is at most `t` exactly when `E(x, H x) ≤ t x · N x`, where `N` of the paper
is the inverse of the lower right block. -/
theorem F4.skewQuot_le_iff {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E)
    (H : Mat d) {t : ℝ} (ht : 0 ≤ t) :
    F4.skewQuot E H ≤ t ↔ ∀ x : Vec d,
      blockForm E (x, matVecMul H x) ≤ t * vecDot x (matVecMul E.lowerRight⁻¹ x) := by
  obtain ⟨hRR, hRT, hdet⟩ := F4.exists_sqrt (posDef_lowerRight hE hpos)
  unfold F4.skewQuot
  simp only [F4.blockForm_skew hE hpos]
  set R := psdSqrt E.lowerRight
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

/-! ## Attainment -/

theorem F4.continuous_opNorm : Continuous (opNorm : Mat d → ℝ) :=
  (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap).norm

theorem F4.opNorm_mul_le (A B : Mat d) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

theorem F4.continuous_skewShift (E : BlockMat d) : Continuous (skewShift E) := by
  have h : Continuous fun H : Mat d => schurM E - H := continuous_const.sub continuous_id
  exact continuous_const.add ((h.matrix_transpose.matrix_mul continuous_const).matrix_mul h)

/-- Coercivity: a bound for `B + (M - H)ᵀ N⁻¹ (M - H)` bounds every entry of `M - H`. -/
theorem F4.sq_entry_le {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E)
    (H : Mat d) (i j : Fin d) :
    (schurM E - H) i j ^ 2 ≤ E.lowerRight⁻¹ i i * opNorm (skewShift E H) := by
  have hN := posDef_lowerRight hE hpos
  obtain ⟨hRR, hRT, hdet⟩ := F4.exists_sqrt hN
  set R := psdSqrt E.lowerRight
  set w : Vec d := (schurM E - H) *ᵥ Pi.single j 1 with hw
  set e : Vec d := Pi.single i 1 with he
  have hwi : (schurM E - H) i j = vecDot (R⁻¹ *ᵥ e) (R *ᵥ w) := by
    rw [vecDot_eq_dotProduct, vecDot_mulVec_left, Matrix.transpose_nonsing_inv, hRT,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, he,
      single_one_dotProduct, hw, Matrix.mulVec_single_one, Matrix.col_apply]
  have hRe : vecNormSq (R⁻¹ *ᵥ e) = E.lowerRight⁻¹ i i := by
    rw [vecNormSq, vecDot_eq_dotProduct, vecDot_mulVec_left, Matrix.transpose_nonsing_inv, hRT,
      Matrix.mulVec_mulVec, ← Matrix.mul_inv_rev, hRR, he, single_one_dotProduct,
      Matrix.mulVec_single_one, Matrix.col_apply]
  have hRw : vecNormSq (R *ᵥ w) = vecDot w (matVecMul E.lowerRight w) := by
    rw [vecNormSq, vecDot_eq_dotProduct, vecDot_mulVec_left, hRT, Matrix.mulVec_mulVec, hRR]
    rfl
  have h1 : vecDot w (matVecMul E.lowerRight w) ≤ opNorm (skewShift E H) := by
    have h2 := (opNorm_le_iff (posSemidef_skewShift hE hpos H) (opNorm_nonneg _)).1 le_rfl
      (Pi.single j 1)
    have h3 : vecNormSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot_eq_dotProduct]
    have h4 : vecDot (Pi.single j 1) (matVecMul (skewShift E H) (Pi.single j 1)) =
        vecDot (Pi.single j 1) (matVecMul (schurB E) (Pi.single j 1)) +
          vecDot w (matVecMul E.lowerRight w) := by
      simp only [skewShift, hw, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.add_mulVec,
        dotProduct_add, ← Matrix.mulVec_mulVec]
      rw [vecDot_mulVec_left (schurM E - H)]
    have h5 := (posDef_schurB hE hpos).posSemidef.dotProduct_mulVec_nonneg
      (Pi.single j (1 : ℝ))
    rw [star_trivial, ← matVecMul_eq_mulVec, ← vecDot_eq_dotProduct] at h5
    rw [h3, h4, mul_one] at h2
    linarith
  calc (schurM E - H) i j ^ 2 = vecDot (R⁻¹ *ᵥ e) (R *ᵥ w) ^ 2 := by rw [hwi]
    _ ≤ vecNormSq (R⁻¹ *ᵥ e) * vecNormSq (R *ᵥ w) := by
      simpa [vecNormSq, vecDot, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R⁻¹ *ᵥ e) (R *ᵥ w)
    _ ≤ _ := by
      rw [hRe, hRw]
      exact mul_le_mul_of_nonneg_left h1 hN.inv.posSemidef.diag_nonneg

/-- A continuous function of the skew matrix that controls `‖B + (M - H)ᵀ N⁻¹ (M - H)‖` attains
its minimum over the skew matrices. -/
theorem F4.exists_skew_min {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E)
    {f : Mat d → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ H, opNorm (skewShift E H) ≤ c * f H) :
    ∃ H : Mat d, IsSkewMat H ∧ ∀ H' : Mat d, IsSkewMat H' → f H ≤ f H' := by
  set s : Set (Mat d) := {H | IsSkewMat H ∧ f H ≤ f 0} with hs
  set r : Fin d → Fin d → ℝ := fun i j =>
    |schurM E i j| + √(E.lowerRight⁻¹ i i * (c * f 0)) with hr
  have hclosed : IsClosed s :=
    (isClosed_eq (continuous_id.matrix_transpose) continuous_neg).inter
      (isClosed_le hf continuous_const)
  have hsub : s ⊆ Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.Icc (-r i j) (r i j) := by
    intro H hH i _ j _
    have h1 : (schurM E - H) i j ^ 2 ≤ E.lowerRight⁻¹ i i * (c * f 0) :=
      (F4.sq_entry_le hE hpos H i j).trans (mul_le_mul_of_nonneg_left
        ((h H).trans (mul_le_mul_of_nonneg_left hH.2 hc))
        (posDef_lowerRight hE hpos).inv.posSemidef.diag_nonneg)
    have h2 := Real.abs_le_sqrt h1
    rw [Matrix.sub_apply] at h2
    have h3 := abs_sub_abs_le_abs_sub (H i j) (schurM E i j)
    rw [abs_sub_comm] at h3
    exact Set.mem_Icc.2 (abs_le.1 (by simp only [hr]; linarith))
  have hcpt : IsCompact s :=
    (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
      isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨H, hH, hmin⟩ := hcpt.exists_isMinOn ⟨0, F4.isSkewMat_zero, le_rfl⟩ hf.continuousOn
  refine ⟨H, hH.1, fun H' hH' => ?_⟩
  by_cases h' : f H' ≤ f 0
  · exact hmin ⟨hH', h'⟩
  · exact hH.2.trans (le_of_not_ge h')

/-- The first minimum of (1.3) is attained. -/
theorem F4.exists_referenceMinimizer {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hpos : BlockPosDef E) : ∃ H : Mat d, IsSkewMat H ∧
      opNorm (skewShift E H) = referenceLambda E := by
  obtain ⟨H, hH, hmin⟩ := F4.exists_skew_min hE hpos
    (F4.continuous_opNorm.comp (F4.continuous_skewShift E)) zero_le_one
    (fun H => (one_mul _).ge)
  refine ⟨H, hH, le_antisymm (le_csInf ⟨_, H, hH, rfl⟩ ?_) (csInf_le ⟨0, ?_⟩ ⟨H, hH, rfl⟩)⟩
  · rintro _ ⟨H', hH', rfl⟩
    exact hmin H' hH'
  · rintro _ ⟨H', _, rfl⟩
    exact opNorm_nonneg _

/-- The third minimum of (1.3) is attained. -/
theorem F4.exists_skewQuot_eq {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hpos : BlockPosDef E) : ∃ H : Mat d, IsSkewMat H ∧ F4.skewQuot E H = blockContrast E := by
  obtain ⟨-, -, hdet⟩ := F4.exists_sqrt (posDef_lowerRight hE hpos)
  set R := psdSqrt E.lowerRight with hR
  have hf : Continuous (F4.skewQuot E) :=
    F4.continuous_opNorm.comp
      ((continuous_const.matrix_mul (F4.continuous_skewShift E)).matrix_mul continuous_const)
  have hle : ∀ H, opNorm (skewShift E H) ≤ opNorm R⁻¹ * opNorm R⁻¹ * F4.skewQuot E H := by
    intro H
    have e : skewShift E H = R⁻¹ * (R * skewShift E H * R) * R⁻¹ := by
      rw [Matrix.mul_assoc R, Matrix.nonsing_inv_mul_cancel_left _ _ hdet,
        Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    calc opNorm (skewShift E H) = opNorm (R⁻¹ * (R * skewShift E H * R) * R⁻¹) := by rw [← e]
      _ ≤ opNorm R⁻¹ * opNorm (R * skewShift E H * R) * opNorm R⁻¹ :=
        (F4.opNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (F4.opNorm_mul_le _ _) (opNorm_nonneg _))
      _ = _ := by
        rw [F4.skewQuot, ← hR]
        ring
  obtain ⟨H, hH, hmin⟩ := F4.exists_skew_min hE hpos hf
    (mul_nonneg (opNorm_nonneg R⁻¹) (opNorm_nonneg R⁻¹)) hle
  refine ⟨H, hH, le_antisymm ?_ (F4.blockContrast_le_skewQuot E hH)⟩
  refine le_csInf ⟨_, H, hH, rfl⟩ ?_
  rintro _ ⟨H', hH', rfl⟩
  exact hmin H' hH'

end HDHC
