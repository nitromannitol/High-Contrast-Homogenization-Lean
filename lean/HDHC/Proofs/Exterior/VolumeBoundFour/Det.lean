module

public import HDHC.Defs.Exterior.Class
public import HDHC.Proofs.Compact.ShapeAxioms.Forms

/-!
# The determinant from two large eigenvalues

Helper of the target `VolumeBoundFour.Stmt`: if all eigenvalues of `M` are at least `l` and there is
a plane on which the form of `M` is at least `r`, then `‖M‖ r l^{d-2} ≤ det M`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace HDHC.X1

theorem det_ge_of_plane {d : ℕ} {M : Mat d} (hM : M.PosSemidef) (hd : 2 ≤ d) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hlow : ∀ a : Vec d, l * vecNormSq a ≤ a ⬝ᵥ (M *ᵥ a))
    {v w : Vec d} (hv : vecNormSq v = 1) (hw : vecNormSq w = 1) (hvw : vecDot v w = 0)
    (hplane : ∀ s t : ℝ, r * (s ^ 2 + t ^ 2) ≤
      vecDot (s • v + t • w) (M *ᵥ (s • v + t • w))) :
    opNorm M * r * l ^ (d - 2) ≤ M.det := by
  have hH := hM.1
  set μ := hH.eigenvalues with hμ
  set e : Fin d → Vec d := fun i => (hH.eigenvectorBasis i).ofLp with he
  have hsym : Mᵀ = M := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hH.eq
  have heig : ∀ i, M *ᵥ e i = μ i • e i := fun i => hH.mulVec_eigenvectorBasis i
  -- Parseval
  have hpars : ∀ a b : Vec d, a ⬝ᵥ b = ∑ i, (e i ⬝ᵥ a) * (e i ⬝ᵥ b) := by
    intro a b
    have h := hH.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm, ← h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dotProduct_comm b]
  have hform : ∀ a : Vec d, a ⬝ᵥ (M *ᵥ a) = ∑ i, μ i * (e i ⬝ᵥ a) ^ 2 := by
    intro a
    rw [hpars a (M *ᵥ a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, heig, smul_dotProduct, smul_eq_mul]
    ring
  have hnorm : ∀ a : Vec d, vecNormSq a = ∑ i, (e i ⬝ᵥ a) ^ 2 := by
    intro a
    rw [CompactK1.vecNormSq_eq_dotProduct', hpars a a]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hlμ : ∀ i, l ≤ μ i := fun i => by
    have h1 : vecNormSq (e i) = 1 := by
      rw [← norm_toLp_sq]
      have : WithLp.toLp 2 (e i) = hH.eigenvectorBasis i := rfl
      rw [this, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h2 := hlow (e i)
    rw [h1, mul_one, heig, dotProduct_smul, smul_eq_mul, ← CompactK1.vecNormSq_eq_dotProduct', h1,
      mul_one] at h2
    exact h2
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hl.trans (hlμ i)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  have htop : opNorm M ≤ μ i0 := by
    refine (opNorm_le_iff hM (hμ0 i0)).2 fun a => ?_
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hform a, hnorm a, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) (sq_nonneg _)
  -- a second large eigenvalue
  have hsecond : ∃ i, i ≠ i0 ∧ r ≤ μ i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, t, hst, hperp⟩ : ∃ s t : ℝ, 0 < s ^ 2 + t ^ 2 ∧
        s * (e i0 ⬝ᵥ v) + t * (e i0 ⬝ᵥ w) = 0 := by
      by_cases h : e i0 ⬝ᵥ v = 0
      · exact ⟨1, 0, by norm_num, by rw [h]; ring⟩
      · exact ⟨e i0 ⬝ᵥ w, -(e i0 ⬝ᵥ v), by rw [neg_sq]; positivity, by ring⟩
    set x := s • v + t • w with hx
    have hxx : vecNormSq x = s ^ 2 + t ^ 2 := by
      have hwv : w ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hvw
      have hvw' : v ⬝ᵥ w = 0 := hvw
      rw [CompactK1.vecNormSq_eq_dotProduct'] at hv hw ⊢
      simp only [hx, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hv, hw, hwv, hvw']
      ring
    have hx0 : e i0 ⬝ᵥ x = 0 := by
      simp only [hx, dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact hperp
    have hsum : 0 < ∑ i, (e i ⬝ᵥ x) ^ 2 := by rw [← hnorm, hxx]; exact hst
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    have hj0 : j ≠ i0 := by
      rintro rfl
      exact hj (by rw [hx0]; ring)
    have hlt : ∑ i, μ i * (e i ⬝ᵥ x) ^ 2 < ∑ i, r * (e i ⬝ᵥ x) ^ 2 := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · by_cases hi : i = i0
        · rw [hi, hx0]; simp
        · exact mul_le_mul_of_nonneg_right (hcon i hi).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (hcon j hj0) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj))
    rw [← Finset.mul_sum, ← hnorm, hxx, ← hform] at hlt
    exact absurd (hplane s t) (not_le.2 hlt)
  obtain ⟨i1, hi1, hri1⟩ := hsecond
  have hdet : M.det = ∏ i, μ i := by
    rw [hH.det_eq_prod_eigenvalues]
    rfl
  have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.2 ⟨hi1, Finset.mem_univ _⟩
  rw [hdet, ← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase _ μ hmem, ← mul_assoc]
  have hcard : ((Finset.univ.erase i0).erase i1).card = d - 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest : l ^ (d - 2) ≤ ∏ i ∈ (Finset.univ.erase i0).erase i1, μ i := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hl) fun i _ => hlμ i
  exact mul_le_mul (mul_le_mul htop hri1 hr (hμ0 i0)) hrest (pow_nonneg hl _)
    (mul_nonneg (hμ0 i0) (hμ0 i1))

end HDHC.X1
