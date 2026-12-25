import HDHC.Defs.SanityLinear
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Defs.Data
import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix facts for `p:data`

Used by the proof of `HDHC.Plane.Data.Stmt`.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace HDHC.Plane.P6

variable {s A : Mat 2} {B : ℝ}

theorem opNorm_eq_norm (A : Mat 2) : opNorm A = ‖A‖ := rfl

theorem opNorm_transpose (A : Mat 2) : opNorm Aᵀ = opNorm A := by
  rw [opNorm_eq_norm, opNorm_eq_norm, ← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose]

theorem symmPart_eq_smul (A : Mat 2) : symmPart A = (2⁻¹ : ℝ) • (A + Aᵀ) := by
  ext i j
  simp [symmPart]
  ring

theorem skewPart_eq_smul (A : Mat 2) : skewPart A = (2⁻¹ : ℝ) • (A - Aᵀ) := by
  ext i j
  simp [skewPart]
  ring

theorem opNorm_symmPart_le (A : Mat 2) : opNorm (symmPart A) ≤ opNorm A := by
  have h := norm_add_le A Aᵀ
  rw [← opNorm_eq_norm Aᵀ, opNorm_transpose] at h
  rw [symmPart_eq_smul, opNorm_eq_norm, norm_smul, opNorm_eq_norm A]
  rw [opNorm_eq_norm] at h
  rw [show ‖(2⁻¹ : ℝ)‖ = 2⁻¹ by norm_num]
  linarith

theorem opNorm_skewPart_le (A : Mat 2) : opNorm (skewPart A) ≤ opNorm A := by
  have h := norm_sub_le A Aᵀ
  rw [← opNorm_eq_norm Aᵀ, opNorm_transpose] at h
  rw [skewPart_eq_smul, opNorm_eq_norm, norm_smul, opNorm_eq_norm A]
  rw [opNorm_eq_norm] at h
  rw [show ‖(2⁻¹ : ℝ)‖ = 2⁻¹ by norm_num]
  linarith

theorem isSkewMat_skewPart (A : Mat 2) : IsSkewMat (skewPart A) := by
  ext i j
  simp [skewPart]
  ring

theorem symmPart_add_skewPart (A : Mat 2) : symmPart A + skewPart A = A := by
  ext i j
  simp [symmPart, skewPart]
  ring

theorem symmPart_transpose_eq (A : Mat 2) : (symmPart A)ᵀ = symmPart A := by
  ext i j
  simp [symmPart, add_comm]

theorem transpose_eq_symmPart_sub (A : Mat 2) : Aᵀ = symmPart A - skewPart A := by
  ext i j
  simp [symmPart, skewPart]
  ring

theorem skewPart_of_isSymm (h : sᵀ = s) : skewPart s = 0 := by
  ext i j
  have : s j i = s i j := by simpa using congrFun (congrFun h i) j
  simp [skewPart, this]

theorem vecDot_self_le_of_le_opNorm (hs : s.PosSemidef) (h : opNorm s ≤ B) (x : Vec 2) :
    vecDot x (matVecMul s x) ≤ B * vecNormSq x :=
  (opNorm_le_iff hs ((opNorm_nonneg _).trans h)).1 h x

/-- `|s⁻¹| ≤ μ⁻¹` if `s ≥ μ`. -/
theorem opNorm_inv_le (hs : s.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x : Vec 2, μ * vecNormSq x ≤ vecDot x (matVecMul s x)) : opNorm s⁻¹ ≤ μ⁻¹ := by
  refine (opNorm_le_iff hs.inv.posSemidef (inv_nonneg.2 hμ.le)).2 fun x => ?_
  set y : Vec 2 := s⁻¹ *ᵥ x with hy
  have hu : IsUnit s.det := hs.det_pos.ne'.isUnit
  have hsy : s *ᵥ y = x := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h1 := h y
  rw [matVecMul_eq_mulVec, hsy] at h1
  have h2 : vecDot x (matVecMul s⁻¹ x) = vecDot x y := rfl
  have h3 : vecDot y x = vecDot x y := dotProduct_comm _ _
  rw [h3] at h1
  -- `0 ≤ |x - μ y|²`
  have h4 : 0 ≤ vecNormSq (x - μ • y) := vecNormSq_nonneg _
  have h5 : vecNormSq (x - μ • y) = vecNormSq x - 2 * μ * vecDot x y + μ ^ 2 * vecNormSq y := by
    simp only [vecNormSq, vecDot_eq_dotProduct, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm y x]
    ring
  have h6 : μ * (μ * vecNormSq y) ≤ μ * vecDot x y := mul_le_mul_of_nonneg_left h1 hμ.le
  rw [h2, ← div_eq_inv_mul, le_div_iff₀ hμ]
  nlinarith

/-! ## The square root and `𝐪` -/

theorem isUnit_det_psdSqrt (hs : s.PosDef) : IsUnit (psdSqrt s).det :=
  P1.isUnit_det_psdSqrt hs

theorem vecNormSq_psdSqrt (hs : s.PosDef) (x : Vec 2) :
    vecNormSq (matVecMul (psdSqrt s) x) = vecDot x (matVecMul s x) := by
  simp only [vecNormSq, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, psdSqrt_transpose, mulVec_mulVec,
    psdSqrt_mul_self hs.posSemidef, dotProduct_comm]

theorem vecNormSq_psdSqrt_inv (hs : s.PosDef) (x : Vec 2) :
    vecNormSq (matVecMul (psdSqrt s)⁻¹ x) = vecDot x (matVecMul s⁻¹ x) := by
  have hT : ((psdSqrt s)⁻¹)ᵀ = (psdSqrt s)⁻¹ := by
    rw [transpose_nonsing_inv, psdSqrt_transpose]
  have hSS : (psdSqrt s)⁻¹ * (psdSqrt s)⁻¹ = s⁻¹ := by
    rw [← Matrix.mul_inv_rev, psdSqrt_mul_self hs.posSemidef]
  simp only [vecNormSq, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, mulVec_mulVec, hSS, dotProduct_comm]

/-- The test vector may be moved through the symmetric matrix. -/
theorem vecDot_matVecMul_comm {M : Mat 2} (h : Mᵀ = M) (x y : Vec 2) :
    vecDot x (matVecMul M y) = vecDot (matVecMul M x) y := by
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

theorem vecDot_psdSqrt_inv_cancel (hs : s.PosDef) (η v : Vec 2) :
    vecDot (matVecMul (psdSqrt s)⁻¹ η) (matVecMul (psdSqrt s) v) = vecDot η v := by
  have hT : ((psdSqrt s)⁻¹)ᵀ = (psdSqrt s)⁻¹ := by
    rw [transpose_nonsing_inv, psdSqrt_transpose]
  rw [← vecDot_matVecMul_comm hT]
  congr 1
  simp only [matVecMul_eq_mulVec]
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_psdSqrt hs), one_mulVec]

theorem vecDot_psdSqrt_cancel (hs : s.PosDef) (η v : Vec 2) :
    vecDot (matVecMul (psdSqrt s) η) (matVecMul (psdSqrt s)⁻¹ v) = vecDot η v := by
  rw [← vecDot_matVecMul_comm (psdSqrt_transpose s)]
  congr 1
  simp only [matVecMul_eq_mulVec]
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_psdSqrt hs), one_mulVec]

/-- `I ≤ 𝐪 ≤ B`, when `|s| ≤ B` and `|s⁻¹| ≤ B`. -/
theorem isShape_shape (hs : s.PosDef) (hB : 0 ≤ B) (h1 : opNorm s ≤ B) (h2 : opNorm s⁻¹ ≤ B) :
    IsShape (shape s) B := by
  set c := opNorm s⁻¹ with hc
  have hc0 : 0 < c := P1.opNorm_inv_pos hs
  set S := psdSqrt s with hS
  set q : Mat 2 := shape s with hq
  have hqS : q = √c • S := rfl
  have hqT : qᵀ = q := by rw [hqS, transpose_smul, hS, psdSqrt_transpose]
  have hqpsd : q.PosSemidef := by
    rw [hqS]
    exact (psdSqrt_posSemidef s).smul (Real.sqrt_nonneg c)
  have hsq : ∀ x : Vec 2, vecNormSq (matVecMul q x) = c * vecDot x (matVecMul s x) := by
    intro x
    have h3 : matVecMul q x = √c • matVecMul S x := by
      rw [hqS, matVecMul_eq_mulVec, smul_mulVec]
      rfl
    have h4 := vecNormSq_psdSqrt hs x
    rw [← hS] at h4
    rw [h3, ← h4]
    simp only [vecNormSq, vecDot_eq_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hc0.le]
  -- `|x|² ≤ |𝐪 x|²`
  have hlow : ∀ x : Vec 2, vecNormSq x ≤ vecNormSq (matVecMul q x) := by
    intro x
    have hu : IsUnit S.det := isUnit_det_psdSqrt hs
    set y := S *ᵥ x with hy
    have hx : S⁻¹ *ᵥ y = x := by rw [hy, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    have h3 := vecNormSq_psdSqrt_inv hs y
    rw [← hS, matVecMul_eq_mulVec, hx] at h3
    have h4 := vecDot_self_le_of_le_opNorm hs.inv.posSemidef le_rfl y
    rw [← h3, ← hc] at h4
    have h5 := vecNormSq_psdSqrt hs x
    rw [← hS, matVecMul_eq_mulVec, ← hy] at h5
    rw [hsq, ← h5]
    exact h4
  have hone : (q - 1).PosSemidef := by
    have hH : (q - 1).IsHermitian := hqpsd.isHermitian.sub isHermitian_one
    refine hH.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
    set v : Vec 2 := (hH.eigenvectorBasis i).ofLp with hv
    set μ := hH.eigenvalues i with hμ
    have h3 : (q - 1) *ᵥ v = μ • v := hH.mulVec_eigenvectorBasis i
    have h4 : matVecMul q v = (1 + μ) • v := by
      rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at h3
      rw [matVecMul_eq_mulVec, h3, add_smul, one_smul, add_comm]
    have hv0 : v ≠ 0 := by
      intro h0
      have h5 : hH.eigenvectorBasis i = 0 := by
        rw [hv] at h0
        exact (WithLp.ofLp_eq_zero 2).1 h0
      have h6 := hH.eigenvectorBasis.orthonormal.1 i
      rw [h5, norm_zero] at h6
      exact zero_ne_one h6
    have hn : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt vecNormSq_eq_zero.1 hv0))
    have h5 := hlow v
    have h6 : 0 ≤ v ⬝ᵥ (q *ᵥ v) := by
      simpa using hqpsd.dotProduct_mulVec_nonneg v
    have h7 : vecNormSq ((1 + μ) • v) = (1 + μ) ^ 2 * vecNormSq v := by
      simp only [vecNormSq, vecDot_eq_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h4, h7] at h5
    rw [← matVecMul_eq_mulVec, h4, dotProduct_smul, smul_eq_mul] at h6
    have h8 : 0 ≤ 1 + μ := nonneg_of_mul_nonneg_left h6 hn
    have h9 : 1 ≤ (1 + μ) ^ 2 := le_of_mul_le_mul_right (by rwa [one_mul]) hn
    have h10 : 1 ≤ 1 + μ := (one_le_sq_iff₀ h8).1 h9
    change (0 : ℝ) ≤ μ
    linarith
  have hnorm : opNorm q ≤ B := by
    have h3 : ‖S‖ * ‖S‖ = opNorm s := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hS,
        psdSqrt_transpose, psdSqrt_mul_self hs.posSemidef, opNorm_eq_norm]
    have h4 : opNorm q = √c * ‖S‖ := by
      rw [opNorm_eq_norm, hqS, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c)]
    have h5 : ‖S‖ ≤ √B := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hB, sq, h3]
      exact h1
    rw [h4]
    calc √c * ‖S‖ ≤ √B * √B :=
          mul_le_mul (Real.sqrt_le_sqrt h2) h5 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB
  refine ⟨hqT, fun x => ?_, fun x => ?_⟩
  · have h3 := hone.dotProduct_mulVec_nonneg x
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at h3
    exact h3
  · exact vecDot_self_le_of_le_opNorm hqpsd hnorm x

theorem isShape_mono {q : Mat 2} {Λ Λ' : ℝ} (h : IsShape q Λ) (hΛ : Λ ≤ Λ') : IsShape q Λ' :=
  ⟨h.isSymm, h.one_le, fun x =>
    (h.le x).trans (mul_le_mul_of_nonneg_right hΛ (vecNormSq_nonneg x))⟩

end HDHC.Plane.P6
