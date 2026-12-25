module

public import HDHC.Statements.Foundation.RelNormLoewner
public import HDHC.Defs.SanityLinear

/-!
# The norm in the definition of `H_C` as an inequality of forms

Proof of `RelNormLoewner.Stmt`: congruence by the square root of `E⁻¹`.
-/

public section

namespace HDHC

open Matrix

variable {d : ℕ}

/-- The quadratic form of a block matrix, written with the full matrix on `ℝ^{2d}`. -/
theorem F4.dotProduct_blockFull_mulVec (A : BlockMat d) (b : BlockVec d) :
    Sum.elim b.1 b.2 ⬝ᵥ (blockFull A *ᵥ Sum.elim b.1 b.2) = blockForm A b := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, blockFull, blockMatEntry, blockForm,
    blockVecDot, blockMatVecMul, vecDot, matVecMul, mul_add, Finset.sum_add_distrib]
  abel

/-- A symmetric block matrix has a Hermitian full matrix. -/
theorem F4.isHermitian_blockFull {A : BlockMat d} (hA : IsSymmetricBlockMat A) :
    (blockFull A).IsHermitian := by
  ext α β
  exact hA β α

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The operator norm of a positive semidefinite matrix is at most `t` exactly when its quadratic
form is at most `t` times the squared Euclidean length. -/
theorem F4.norm_toEuclideanCLM_le_iff {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := n) (𝕜 := ℝ) C‖ ≤ t ↔ ∀ x : n → ℝ, x ⬝ᵥ (C *ᵥ x) ≤ t * (x ⬝ᵥ x) := by
  have hsq : ∀ x : n → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  constructor
  · intro h x
    have h1 := real_inner_le_norm (WithLp.toLp 2 x)
      (toEuclideanCLM (n := n) (𝕜 := ℝ) C (WithLp.toLp 2 x))
    rw [inner_toEuclideanCLM] at h1
    have h2 := (toEuclideanCLM (n := n) (𝕜 := ℝ) C).le_of_opNorm_le h (WithLp.toLp 2 x)
    calc x ⬝ᵥ (C *ᵥ x) ≤ _ := h1
      _ ≤ ‖WithLp.toLp 2 x‖ * (t * ‖WithLp.toLp 2 x‖) := by gcongr
      _ = t * (x ⬝ᵥ x) := by rw [← hsq]; ring
  · intro h
    obtain ⟨Z, rfl⟩ : ∃ Z : Matrix n n ℝ, C = Zᴴ * Z := ⟨CFC.sqrt C, by
      rw [(CFC.sqrt_nonneg C).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self C hC.nonneg]⟩
    have hZ : ‖toEuclideanCLM (n := n) (𝕜 := ℝ) Z‖ ≤ √t := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg t) fun x => ?_
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt ht]
      have h1 := h x.ofLp
      rw [← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial, mulVec_transpose,
        dotProduct_comm, ← dotProduct_mulVec] at h1
      calc _ = (Z *ᵥ x.ofLp) ⬝ᵥ (Z *ᵥ x.ofLp) := hsq _
        _ ≤ t * (x.ofLp ⬝ᵥ x.ofLp) := h1
        _ = _ := by rw [← hsq]
    calc ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (Zᴴ * Z)‖ = ‖Z‖ * ‖Z‖ :=
          l2_opNorm_conjTranspose_mul_self Z
      _ ≤ √t * √t := mul_le_mul hZ hZ (norm_nonneg _) (Real.sqrt_nonneg t)
      _ = t := Real.mul_self_sqrt ht

theorem RelNormLoewner.proof : RelNormLoewner.Stmt := by
  intro d A E hA hA0 hE hEp t ht
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have key : ∀ v : BlockCoord d → ℝ, ∃ b : BlockVec d, v = Sum.elim b.1 b.2 :=
    fun v => ⟨(v ∘ Sum.inl, v ∘ Sum.inr), (Sum.elim_comp_inl_inr v).symm⟩
  have h𝔼 : (blockFull E).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (F4.isHermitian_blockFull hE) fun v hv => ?_
    obtain ⟨b, rfl⟩ := key v
    rw [star_trivial, F4.dotProduct_blockFull_mulVec]
    refine hEp b fun hb => hv ?_
    subst hb
    ext (i | i) <;> rfl
  have h𝔸 : (blockFull A).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (F4.isHermitian_blockFull hA) fun v => ?_
    obtain ⟨b, rfl⟩ := key v
    rw [star_trivial, F4.dotProduct_blockFull_mulVec]
    exact hA0 b
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨S, hS, hSS, hnorm⟩ : ∃ S : Matrix (BlockCoord d) (BlockCoord d) ℝ,
      Sᵀ = S ∧ S * S = (blockFull E)⁻¹ ∧ blockRelNorm A E =
        ‖toEuclideanCLM (n := BlockCoord d) (𝕜 := ℝ) (S * blockFull A * S)‖ := by
    refine ⟨CFC.sqrt (blockFull E)⁻¹, ?_, ?_, rfl⟩
    · rw [← conjTranspose_eq_transpose_of_trivial]
      exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
    · exact CFC.sqrt_mul_sqrt_self _ h𝔼.inv.posSemidef.nonneg
  have hdet : IsUnit (blockFull E).det := h𝔼.det_pos.ne'.isUnit
  have h1 : S * (S * blockFull E) = 1 := by
    rw [← Matrix.mul_assoc, hSS, nonsing_inv_mul _ hdet]
  have h2 : S * blockFull E * S = 1 := mul_eq_one_comm.1 h1
  have conj : ∀ (M : Matrix (BlockCoord d) (BlockCoord d) ℝ) (x : BlockCoord d → ℝ),
      x ⬝ᵥ ((S * M * S) *ᵥ x) = (S *ᵥ x) ⬝ᵥ (M *ᵥ (S *ᵥ x)) := by
    intro M x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS]
  have hC : (S * blockFull A * S).PosSemidef := by
    have h := h𝔸.conjTranspose_mul_mul_same S
    rwa [conjTranspose_eq_transpose_of_trivial, hS] at h
  have hone : ∀ x : BlockCoord d → ℝ, x ⬝ᵥ x = (S *ᵥ x) ⬝ᵥ (blockFull E *ᵥ (S *ᵥ x)) := by
    intro x
    rw [← conj, h2, one_mulVec]
  rw [hnorm]
  refine (F4.norm_toEuclideanCLM_le_iff hC ht).trans ?_
  constructor
  · intro h b
    have hx : S *ᵥ ((S * blockFull E) *ᵥ Sum.elim b.1 b.2) = Sum.elim b.1 b.2 := by
      rw [mulVec_mulVec, h1, one_mulVec]
    have h3 := h ((S * blockFull E) *ᵥ Sum.elim b.1 b.2)
    rwa [conj, hone, hx, F4.dotProduct_blockFull_mulVec,
      F4.dotProduct_blockFull_mulVec] at h3
  · intro h x
    obtain ⟨b, hb⟩ := key (S *ᵥ x)
    rw [conj, hone, hb, F4.dotProduct_blockFull_mulVec, F4.dotProduct_blockFull_mulVec]
    exact h b

end HDHC
