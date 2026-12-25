module

public import HDHC.Defs.Foundation
import HDHC.Defs.SanityLinear
import Mathlib.Analysis.Matrix.PosDef

/-!
# The determinant of a matrix below a multiple of another one

Helper of the target `DeterminantRatio.Stmt`: if `N ≤ θ M` as quadratic forms, then `det N / det M`
is at most `θ^{d-1} ‖N‖ / ‖M‖`. No min-max theorem is used: `det` is the product of the eigenvalues
of `M^{-1/2} N M^{-1/2}`, and the smallest one is bounded by the quotient at a top eigenvector of
`M`.
-/

public section

open Matrix

namespace HDHC.ThreeRatio

variable {d : ℕ}

private theorem dotProduct_self_eq (a : Vec d) : a ⬝ᵥ a = vecNormSq a := by
  rw [vecNormSq, vecDot_eq_dotProduct]

/-- A lower bound for the eigenvalues is a lower bound for the quadratic form, and the same from
above. -/
private theorem form_bounds_of_eigenvalues {H : Mat d} (hH : H.IsHermitian) (r : ℝ) (a : Vec d) :
    ((∀ i, r ≤ hH.eigenvalues i) → r * (a ⬝ᵥ a) ≤ a ⬝ᵥ (H *ᵥ a)) ∧
    ((∀ i, hH.eigenvalues i ≤ r) → a ⬝ᵥ (H *ᵥ a) ≤ r * (a ⬝ᵥ a)) := by
  set U : Mat d := (hH.eigenvectorUnitary : Mat d) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hsp : H = U * diagonal hH.eigenvalues * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hconj : ∀ f : Fin d → ℝ, (∀ i, 0 ≤ f i) → 0 ≤ a ⬝ᵥ ((U * diagonal f * star U) *ᵥ a) := by
    intro f hf
    have h := ((posSemidef_diagonal_iff.2 hf).mul_mul_conjTranspose_same U).dotProduct_mulVec_nonneg
      a
    simpa only [star_trivial, ← star_eq_conjTranspose] using h
  have hshift : ∀ s t : ℝ, U * diagonal (fun i => s * hH.eigenvalues i + t) * star U =
      s • H + t • 1 := by
    intro s t
    have : diagonal (fun i => s * hH.eigenvalues i + t) =
        s • diagonal hH.eigenvalues + t • (1 : Mat d) := by
      rw [smul_one_eq_diagonal, ← diagonal_smul, diagonal_add]
      rfl
    rw [this, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, Matrix.mul_one, hUU, ← hsp]
  constructor
  · intro h
    have h0 := hconj (fun i => 1 * hH.eigenvalues i + -r) fun i => by linarith [h i]
    rw [hshift, one_smul, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at h0
    linarith
  · intro h
    have h0 := hconj (fun i => -1 * hH.eigenvalues i + r) fun i => by linarith [h i]
    rw [hshift, neg_one_smul, add_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at h0
    linarith

/-- A positive definite matrix has a vector at which its form is the operator norm. -/
private theorem exists_top_vector {M : Mat d} (hM : M.PosDef) (hd : 1 ≤ d) :
    ∃ v : Vec d, v ≠ 0 ∧ v ⬝ᵥ (M *ᵥ v) = opNorm M * (v ⬝ᵥ v) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ hM.isHermitian.eigenvalues
    Finset.univ_nonempty
  set μ := hM.isHermitian.eigenvalues j with hμ
  set v : Vec d := ⇑(hM.isHermitian.eigenvectorBasis j) with hv
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := hM.isHermitian.eigenvectorBasis.orthonormal.1 j
    have h2 : hM.isHermitian.eigenvectorBasis j = 0 := PiLp.ext fun i => congrFun h i
    simp [h2] at h1
  have hMv : M *ᵥ v = μ • v := hM.isHermitian.mulVec_eigenvectorBasis j
  have hq : v ⬝ᵥ (M *ᵥ v) = μ * (v ⬝ᵥ v) := by rw [hMv, dotProduct_smul, smul_eq_mul]
  have hvv : 0 < v ⬝ᵥ v := by
    have := dotProduct_star_self_pos_iff.2 hv0
    simpa using this
  have hμ0 : 0 ≤ μ := (hM.eigenvalues_pos j).le
  have hle : opNorm M ≤ μ := by
    refine (opNorm_le_iff hM.posSemidef hμ0).2 fun a => ?_
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← dotProduct_self_eq]
    exact (form_bounds_of_eigenvalues hM.isHermitian μ a).2 fun i => hj i (Finset.mem_univ i)
  have hge : μ ≤ opNorm M := by
    have h := (opNorm_le_iff hM.posSemidef (opNorm_nonneg M)).1 le_rfl v
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← dotProduct_self_eq, hq] at h
    exact le_of_mul_le_mul_right h hvv
  exact ⟨v, hv0, by rw [hq, le_antisymm hle hge]⟩

/-- If the form of `N` is at most `θ` times the form of `M`, then all ordered eigenvalues are
compared by `θ`, except the largest pair, which is kept. -/
theorem det_mul_opNorm_le {M N : Mat d} (hM : M.PosDef) (hN : N.PosDef) (hd : 1 ≤ d) {θ : ℝ}
    (h : ∀ a : Vec d, a ⬝ᵥ (N *ᵥ a) ≤ θ * (a ⬝ᵥ (M *ᵥ a))) :
    N.det * opNorm M ≤ θ ^ (d - 1) * opNorm N * M.det := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set A : Mat d := psdSqrt M with hA
  have hAA : A * A = M := psdSqrt_mul_self hM.posSemidef
  have hAt : Aᵀ = A := psdSqrt_transpose M
  have hAdet : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hM.det_pos.ne' ?_
    rw [← hAA, det_mul, h0, mul_zero]
  set B : Mat d := A⁻¹ * N * A⁻¹ with hB
  have hBq : ∀ a : Vec d, a ⬝ᵥ (B *ᵥ a) = (A⁻¹ *ᵥ a) ⬝ᵥ (N *ᵥ (A⁻¹ *ᵥ a)) := fun a => by
    rw [hB, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_nonsing_inv, hAt]
  have hMq : ∀ a : Vec d, a ⬝ᵥ (M *ᵥ a) = (A *ᵥ a) ⬝ᵥ (A *ᵥ a) := fun a => by
    rw [← hAA, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hAt]
  have hBh : B.IsHermitian := by
    change Bᴴ = B
    rw [conjTranspose_eq_transpose_of_trivial, hB, transpose_mul, transpose_mul,
      transpose_nonsing_inv, hAt, show Nᵀ = N from
        (conjTranspose_eq_transpose_of_trivial N).symm.trans hN.isHermitian, Matrix.mul_assoc]
  have hinv : ∀ a : Vec d, A *ᵥ (A⁻¹ *ᵥ a) = a := fun a => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
  set ev := hBh.eigenvalues with hev
  have hunit : ∀ i, (⇑(hBh.eigenvectorBasis i) : Vec d) ⬝ᵥ ⇑(hBh.eigenvectorBasis i) = 1 := by
    intro i
    rw [dotProduct_self_eq, ← norm_toLp_sq, WithLp.toLp_ofLp,
      hBh.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hquot : ∀ i, ev i =
      (⇑(hBh.eigenvectorBasis i) : Vec d) ⬝ᵥ (B *ᵥ ⇑(hBh.eigenvectorBasis i)) := by
    intro i
    rw [hBh.mulVec_eigenvectorBasis, dotProduct_smul, hunit, smul_eq_mul, mul_one]
  have hnn : ∀ i, 0 ≤ ev i := fun i => by
    rw [hquot, hBq]
    have h0 := hN.posSemidef.dotProduct_mulVec_nonneg (A⁻¹ *ᵥ ⇑(hBh.eigenvectorBasis i))
    rwa [star_trivial] at h0
  have hup : ∀ i, ev i ≤ θ := fun i => by
    rw [hquot, hBq]
    refine (h _).trans_eq ?_
    rw [hMq, hinv, hunit, mul_one]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
  have hmin : ev i₀ * opNorm M ≤ opNorm N := by
    obtain ⟨v, hv0, hv⟩ := exists_top_vector hM hd
    have hvv : 0 < v ⬝ᵥ v := by
      have := dotProduct_star_self_pos_iff.2 hv0
      simpa using this
    have h1 := (form_bounds_of_eigenvalues hBh (ev i₀) (A *ᵥ v)).1
      fun i => hi₀ i (Finset.mem_univ i)
    have h2 : (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = v ⬝ᵥ (N *ᵥ v) := by
      rw [hBq, mulVec_mulVec v A⁻¹, nonsing_inv_mul _ hAdet, one_mulVec]
    have h3 := (opNorm_le_iff hN.posSemidef (opNorm_nonneg N)).1 le_rfl v
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← dotProduct_self_eq] at h3
    rw [h2, ← hMq, hv, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right (h1.trans h3) hvv
  have hθ : 0 ≤ θ := (hnn i₀).trans (hup i₀)
  have hprod : B.det ≤ ev i₀ * θ ^ (d - 1) := by
    have h1 : B.det = ∏ i, ev i := by rw [hBh.det_eq_prod_eigenvalues]; rfl
    rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    refine mul_le_mul_of_nonneg_left ?_ (hnn i₀)
    calc ∏ i ∈ Finset.univ.erase i₀, ev i ≤ ∏ _i ∈ Finset.univ.erase i₀, θ :=
          Finset.prod_le_prod₀ (fun i _ => hnn i) fun i _ => hup i
      _ = θ ^ (d - 1) := by simp
  have hdet : B.det * M.det = N.det := by
    have h1 : A * B * A = N := by
      rw [hB, Matrix.mul_assoc A⁻¹, mul_nonsing_inv_cancel_left A _ hAdet, Matrix.mul_assoc,
        nonsing_inv_mul _ hAdet, Matrix.mul_one]
    have h2 : N.det = A.det * B.det * A.det := by
      conv_lhs => rw [← h1]
      rw [det_mul, det_mul]
    have h3 : M.det = A.det * A.det := by
      conv_lhs => rw [← hAA]
      rw [det_mul]
    rw [h2, h3]
    ring
  have hMdet : 0 ≤ M.det := hM.det_pos.le
  calc N.det * opNorm M = B.det * opNorm M * M.det := by rw [← hdet]; ring
    _ ≤ ev i₀ * θ ^ (d - 1) * opNorm M * M.det :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (opNorm_nonneg M)) hMdet
    _ = θ ^ (d - 1) * (ev i₀ * opNorm M) * M.det := by ring
    _ ≤ θ ^ (d - 1) * opNorm N * M.det :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (pow_nonneg hθ _)) hMdet

end HDHC.ThreeRatio
