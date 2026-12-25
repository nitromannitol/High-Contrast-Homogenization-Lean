module

public import HDHC.Defs.SanityField

/-!
# Further definitions for the foundation of `A(Q)`
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Pairs -/

/-- `𝕁 (g, j) = (j, g)`. -/
def swapPair (X : BlockVec d) : BlockVec d := (X.2, X.1)

/-- `𝓜 X` for the matrix `A = s + k` and `X = (g, j)`: with `y = s⁻¹ (j - k g)` it is
`(s g + k y, y)`. -/
def pairImage (A : Mat d) (X : BlockVec d) : BlockVec d :=
  let y := matVecMul (symmPart A)⁻¹ (X.2 - matVecMul (skewPart A) X.1)
  (matVecMul (symmPart A) X.1 + matVecMul (skewPart A) y, y)

/-- The bilinear form `X · 𝓜 Y` of the energy `|X|²_𝓜`. -/
def pairBilin (A : Mat d) (X Y : BlockVec d) : ℝ :=
  vecDot X.1 (matVecMul (symmPart A) Y.1) +
    vecDot (X.2 - matVecMul (skewPart A) X.1)
      (matVecMul (symmPart A)⁻¹ (Y.2 - matVecMul (skewPart A) Y.1))

/-- A compatible pair on `U`: `(g, j)` in `L²(U)`, `g` the gradient of a function in `H¹(U)` and `j`
divergence-free, that is, orthogonal to the gradients of `H¹₀(U)`. Nothing is assumed at the
boundary. -/
structure IsCompatiblePair (U : Set (Vec d)) (X : Vec d → BlockVec d) : Prop where
  gradient : ∃ u : H1Function U, (fun x => (X x).1) =ᵐ[volume.restrict U] u.grad
  flux_memL2 : MemLp (fun x => (X x).2) 2 (volume.restrict U)
  flux_orthogonal : ∀ v : H10Function U, ∫ x in U, vecDot (X x).2 (v.grad x) ∂volume = 0

/-! ## Cubes -/

/-- The image of a cube under `x ↦ c + r x`. -/
def Cube.affineImage (c : Vec d) (r : ℝ) (Q : Cube d) : Cube d := ⟨c + r • Q.center, r * Q.side⟩

/-- The unit cell `C_z = z + Q_1`. -/
def unitCell (z : Fin d → ℤ) : Cube d := ⟨intVec z, 1⟩

/-! ## Change of units -/

theorem vecNormSq_matVecMul_le (B : Mat d) (η : Vec d) :
    vecNormSq (matVecMul B η) ≤ (∑ i, ∑ j, B i j ^ 2) * vecNormSq η := by
  rw [vecNormSq, vecDot, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := vecDot_sq_le (B i) η
  rw [← sq]
  simpa [vecNormSq, vecDot, matVecMul, sq] using h

theorem vecDot_skew {H : Mat d} (hH : IsSkewMat H) (ξ : Vec d) :
    vecDot ξ (matVecMul H ξ) = 0 := by
  have h : ξ ⬝ᵥ (H *ᵥ ξ) = -(ξ ⬝ᵥ (H *ᵥ ξ)) := by
    conv_lhs => rw [dotProduct_comm, vecDot_mulVec_left, hH, Matrix.neg_mulVec, dotProduct_neg]
  rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  linarith

/-- The matrix `t (A - H)` is elliptic if `A` is elliptic, `t > 0` and `H` is skew. The new
constants depend only on the old ones, on `t` and on `H`. -/
theorem IsEllipticMatrix.rescale {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H)
    {lam Lam : ℝ} (hlam : 0 < lam) : ∃ Lam' : ℝ, t * lam ≤ Lam' ∧
      ∀ A : Mat d, IsEllipticMatrix lam Lam A → IsEllipticMatrix (t * lam) Lam' (t • (A - H)) := by
  set c : ℝ := ∑ i : Fin d, ∑ j : Fin d, (t * (|Lam| + |H i j|)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hl : 0 < t * lam := mul_pos ht hlam
  refine ⟨max (t * lam) (c / (t * lam)), le_max_left _ _, fun A hA => ?_⟩
  set B : Mat d := t • (A - H) with hB
  have hcoer : ∀ ξ : Vec d, t * lam * vecNormSq ξ ≤ vecDot ξ (matVecMul B ξ) := by
    intro ξ
    have h1 := hA.2.2.1 ξ
    have h2 := vecDot_skew hH ξ
    have h3 : vecDot ξ (matVecMul B ξ) =
        t * (vecDot ξ (matVecMul A ξ) - vecDot ξ (matVecMul H ξ)) := by
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hB, Matrix.smul_mulVec,
        Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [h3, h2, sub_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 ht.le
  have hbd : ∀ η : Vec d, vecNormSq (matVecMul B η) ≤ c * vecNormSq η := by
    intro η
    refine (vecNormSq_matVecMul_le B η).trans
      (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg η))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 : |A i j - H i j| ≤ |Lam| + |H i j| :=
      (abs_sub _ _).trans (add_le_add_left ((hA.abs_entry_le i j).trans (le_abs_self _)) _)
    calc |B i j| = t * |A i j - H i j| := by
          rw [hB, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 ht.le
  have hdet : IsUnit B.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h3 := hcoer (x - y)
    rw [matVecMul_eq_mulVec, Matrix.mulVec_sub, sub_eq_zero.2 hxy, vecDot_eq_dotProduct,
      dotProduct_zero] at h3
    exact sub_eq_zero.1 (vecNormSq_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h3 hl) (vecNormSq_nonneg _)))
  refine ⟨hl, le_max_left _ _, hcoer, fun ξ => ?_⟩
  set η : Vec d := matVecMul B⁻¹ ξ with hη
  have hξ : matVecMul B η = ξ := by
    rw [hη, matVecMul_eq_mulVec, matVecMul_eq_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 := hcoer η
  have h2 := hbd η
  rw [hξ] at h1 h2
  have hcomm : vecDot η ξ = vecDot ξ η := dotProduct_comm _ _
  rw [hcomm] at h1
  have hpos : 0 < max (t * lam) (c / (t * lam)) := lt_max_of_lt_left hl
  rw [inv_mul_le_iff₀ hpos]
  have h3 : c ≤ max (t * lam) (c / (t * lam)) * (t * lam) :=
    (div_le_iff₀ hl).1 (le_max_right _ _)
  calc vecNormSq ξ ≤ c * vecNormSq η := h2
    _ ≤ max (t * lam) (c / (t * lam)) * (t * lam) * vecNormSq η :=
        mul_le_mul_of_nonneg_right h3 (vecNormSq_nonneg _)
    _ = max (t * lam) (c / (t * lam)) * (t * lam * vecNormSq η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos.le

/-- The field `t (𝐚 - H)` for `t > 0` and a constant skew matrix `H`. -/
def rescaleCoeff (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H) (a : CoeffSpace d) :
    CoeffSpace d :=
  ⟨a.1.comp (fun A => t • (A - H)) ((continuous_id.sub continuous_const).const_smul t), by
    intro R hR
    obtain ⟨lam, Lam, hlam, _, h⟩ := a.2 R hR
    obtain ⟨Lam', hle, h'⟩ := IsEllipticMatrix.rescale (Lam := Lam) ht hH hlam
    refine ⟨t * lam, Lam', mul_pos ht hlam, hle, ?_⟩
    filter_upwards [h, AEEqFun.coeFn_comp (fun A : Mat d => t • (A - H))
      ((continuous_id.sub continuous_const).const_smul t) a.1] with x hx hcomp hxR
    rw [hcomp]
    exact h' _ (hx hxR)⟩

theorem rescaleCoeff_field (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (a : CoeffSpace d) :
    (rescaleCoeff t ht H hH a).field =ᵐ[volume] fun x => t • (a.field x - H) :=
  AEEqFun.coeFn_comp (fun A : Mat d => t • (A - H))
    ((continuous_id.sub continuous_const).const_smul t) a.1

/-- The factor `(‖N₀⁻¹‖ / Λ₀)^{1/2}`. -/
def balanceFactor (E₀ : BlockMat d) : ℝ := √(opNorm E₀.lowerRight / referenceLambda E₀)

/-- `H₀` is a minimizing skew matrix for `Λ₀`. -/
def IsReferenceMinimizer (E₀ : BlockMat d) (H₀ : Mat d) : Prop :=
  IsSkewMat H₀ ∧ opNorm (skewShift E₀ H₀) = referenceLambda E₀

/-! ## The weights of the cells -/

/-- A block matrix as one matrix on `ℝ^{2d}`. -/
def blockFull (A : BlockMat d) : Matrix (BlockCoord d) (BlockCoord d) ℝ :=
  Matrix.of (blockMatEntry A)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The Euclidean operator norm `‖E^{-1/2} A E^{-1/2}‖` on `ℝ^{2d}`, for symmetric positive
definite `E`. -/
def blockRelNorm (A E : BlockMat d) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := BlockCoord d) (𝕜 := ℝ)
    (CFC.sqrt (blockFull E)⁻¹ * blockFull A * CFC.sqrt (blockFull E)⁻¹)‖

/-- The weight `H_Q` of a cube: the maximum of one and the supremum of `r^γ ‖E₀^{-1/2} A(Q')
E₀^{-1/2}‖` over the triadic descendants `Q'` of `Q`, of side `r`. The paper uses it for unit cells.
It takes values in `[1, ∞]`: the supremum can be infinite. -/
def cellWeight (E₀ : BlockMat d) (γ : ℝ) (Q : Cube d) (a : CoeffSpace d) : ENNReal :=
  max 1 (⨆ (Q' : Cube d) (_ : IsTriadicDescendant Q Q'),
    ENNReal.ofReal (Q'.side ^ γ * blockRelNorm (responseMatrix Q'.toSet a.field) E₀))

/-- The bound `A(Q') ≤ D h r^{-γ} I` of (2.1) for all triadic descendants `Q'` of `Q`, of side
`r`. -/
def HasDescendantBound (γ D h : ℝ) (Q : Cube d) (a : CoeffSpace d) : Prop :=
  ∀ Q' : Cube d, IsTriadicDescendant Q Q' → ∀ b : BlockVec d,
    blockForm (responseMatrix Q'.toSet a.field) b ≤
      D * h * Q'.side ^ (-γ) * (vecNormSq b.1 + vecNormSq b.2)

end

end HDHC
