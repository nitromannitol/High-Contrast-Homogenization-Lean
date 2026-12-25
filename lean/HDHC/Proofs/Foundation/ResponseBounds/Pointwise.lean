module

public import HDHC.Proofs.Foundation.PairMatrixSwap

/-!
# Pointwise bounds of the energy `|X|²_𝓜` by ellipticity constants

Helpers for `HDHC.ResponseBounds.Stmt`. The upper bound uses `s + kᵀ s⁻¹ k ≤ Λ` and `s ≥ λ`; the
lower bound follows from it by the duality `2 X · 𝕁 Y ≤ |X|²_𝓜 + |Y|²_𝓜` of
`HDHC.PairMatrixSwap.Stmt`.
-/

public section

open Matrix

namespace HDHC.F1

variable {d : ℕ} {lam Lam : ℝ} {A : Mat d}

private theorem coercive_pos (hA : IsEllipticMatrix lam Lam A) :
    ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ) := fun ξ hξ =>
  lt_of_lt_of_le (mul_pos hA.1 (lt_of_le_of_ne (vecNormSq_nonneg ξ)
    fun h => hξ (vecNormSq_eq_zero.1 h.symm))) (hA.2.2.1 ξ)

theorem pairEnergy_le (hA : IsEllipticMatrix lam Lam A) (g j : Vec d) :
    pairEnergy A (g, j) ≤ 2 * Lam * vecNormSq g + 2 * lam⁻¹ * vecNormSq j := by
  have hpos := coercive_pos hA
  have hlam : 0 < lam := hA.1
  have hLam : 0 < Lam := lt_of_lt_of_le hA.1 hA.2.1
  set s := symmPart A with hsdef
  set k := skewPart A with hkdef
  have hsT : sᵀ = s := by
    ext i l; simp only [hsdef, Matrix.transpose_apply, symmPart, add_comm]
  have hkT : kᵀ = -k := by
    ext i l; simp only [hkdef, Matrix.transpose_apply, Matrix.neg_apply, skewPart]; ring
  have hsplit : A = s + k := by
    ext i l; simp only [hsdef, hkdef, Matrix.add_apply, symmPart, skewPart]; ring
  have hquad : ∀ ξ : Vec d, ξ ⬝ᵥ (s *ᵥ ξ) = ξ ⬝ᵥ (A *ᵥ ξ) := by
    intro ξ
    have h : ξ ⬝ᵥ (k *ᵥ ξ) = 0 := by
      have h1 : ξ ⬝ᵥ (k *ᵥ ξ) = -(ξ ⬝ᵥ (k *ᵥ ξ)) := by
        conv_lhs => rw [dotProduct_comm, vecDot_mulVec_left, hkT, Matrix.neg_mulVec,
          dotProduct_neg]
      linarith
    conv_rhs => rw [hsplit, Matrix.add_mulVec, dotProduct_add, h, add_zero]
  have hco : ∀ ξ : Vec d, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (s *ᵥ ξ) := fun ξ => by
    rw [hquad]; exact hA.2.2.1 ξ
  have hsdet : IsUnit s.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h := hco (x - y)
    rw [Matrix.mulVec_sub, sub_eq_zero.2 hxy, dotProduct_zero] at h
    exact sub_eq_zero.1 (vecNormSq_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h hlam) (vecNormSq_nonneg _)))
  have hAdet : IsUnit A.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h := hco (x - y)
    rw [hquad, Matrix.mulVec_sub, sub_eq_zero.2 hxy, dotProduct_zero] at h
    exact sub_eq_zero.1 (vecNormSq_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h hlam) (vecNormSq_nonneg _)))
  have hsinv : ∀ w : Vec d, s *ᵥ (s⁻¹ *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hsdet, Matrix.one_mulVec]
  have hcs : ∀ x y : Vec d, (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := fun x y => vecDot_sq_le x y
  have hinv_nonneg : ∀ w : Vec d, 0 ≤ w ⬝ᵥ (s⁻¹ *ᵥ w) := fun w => by
    have h := (mul_nonneg hlam.le (vecNormSq_nonneg (s⁻¹ *ᵥ w))).trans (hco (s⁻¹ *ᵥ w))
    rwa [hsinv, dotProduct_comm] at h
  -- `j · s⁻¹ j ≤ λ⁻¹ |j|²`
  have hj : j ⬝ᵥ (s⁻¹ *ᵥ j) ≤ lam⁻¹ * (j ⬝ᵥ j) := by
    set y := s⁻¹ *ᵥ j with hy
    have h1 : lam * (y ⬝ᵥ y) ≤ j ⬝ᵥ y := by
      have h := hco y
      rwa [hy, hsinv, ← hy, dotProduct_comm y j] at h
    have h0 : 0 ≤ j ⬝ᵥ y := hinv_nonneg j
    have h2 : (j ⬝ᵥ y) * (lam * (j ⬝ᵥ y)) ≤ (j ⬝ᵥ y) * (j ⬝ᵥ j) := by
      calc (j ⬝ᵥ y) * (lam * (j ⬝ᵥ y)) = lam * (j ⬝ᵥ y) ^ 2 := by ring
        _ ≤ lam * ((j ⬝ᵥ j) * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left (hcs j y) hlam.le
        _ = (j ⬝ᵥ j) * (lam * (y ⬝ᵥ y)) := by ring
        _ ≤ (j ⬝ᵥ j) * (j ⬝ᵥ y) := mul_le_mul_of_nonneg_left h1 (vecNormSq_nonneg j)
        _ = _ := by ring
    rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
    rcases h0.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact vecNormSq_nonneg j
    · exact le_of_mul_le_mul_left h2 h
  -- `g · s g + k g · s⁻¹ k g ≤ Λ |g|²`
  have hg : g ⬝ᵥ (s *ᵥ g) + (k *ᵥ g) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ g)) ≤ Lam * (g ⬝ᵥ g) := by
    set w := Aᵀ *ᵥ g with hw
    set z := s⁻¹ *ᵥ w with hz
    set e := g ⬝ᵥ (s *ᵥ g) + (k *ᵥ g) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ g)) with he
    have hw' : w = s *ᵥ g - k *ᵥ g := by
      conv_lhs => rw [hw, hsplit, Matrix.transpose_add, hsT, hkT, Matrix.add_mulVec,
        Matrix.neg_mulVec, ← sub_eq_add_neg]
    have hwz : w ⬝ᵥ z = e := by
      have h1 : z = g - s⁻¹ *ᵥ (k *ᵥ g) := by
        rw [hz, hw', Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hsdet,
          Matrix.one_mulVec]
      have h2 : (s *ᵥ g) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ g)) = g ⬝ᵥ (k *ᵥ g) := by
        rw [vecDot_mulVec_left, hsT, hsinv]
      have h3 : g ⬝ᵥ (s *ᵥ g) = (s *ᵥ g) ⬝ᵥ g := dotProduct_comm _ _
      have h4 : g ⬝ᵥ (k *ᵥ g) = (k *ᵥ g) ⬝ᵥ g := dotProduct_comm _ _
      have h5 : g ⬝ᵥ (k *ᵥ g) = 0 := by
        have h6 : (k *ᵥ g) ⬝ᵥ g = -(g ⬝ᵥ (k *ᵥ g)) := by
          rw [vecDot_mulVec_left, hkT, Matrix.neg_mulVec, dotProduct_neg]
        linarith
      rw [h1, hw', he, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, ← h4, h5, h3]
      ring
    have hgAz : g ⬝ᵥ (A *ᵥ z) = e := by
      rw [dotProduct_comm, vecDot_mulVec_left, dotProduct_comm, ← hw, hwz]
    have hAz : (A *ᵥ z) ⬝ᵥ (A⁻¹ *ᵥ (A *ᵥ z)) = e := by
      have h1 : A⁻¹ *ᵥ (A *ᵥ z) = z := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mulVec]
      rw [h1, dotProduct_comm, ← hquad, hz, hsinv, dotProduct_comm, ← hz, hwz]
    have hlow : Lam⁻¹ * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) ≤ e := hAz ▸ hA.2.2.2 (A *ᵥ z)
    have he0 : 0 ≤ e := (mul_nonneg (inv_nonneg.2 hLam.le) (vecNormSq_nonneg _)).trans hlow
    have hup : (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ Lam * e := by
      rwa [inv_mul_le_iff₀ hLam] at hlow
    have h2 : e * e ≤ e * (Lam * (g ⬝ᵥ g)) := by
      calc e * e = (g ⬝ᵥ (A *ᵥ z)) ^ 2 := by rw [hgAz, sq]
        _ ≤ (g ⬝ᵥ g) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := hcs _ _
        _ ≤ (g ⬝ᵥ g) * (Lam * e) := mul_le_mul_of_nonneg_left hup (vecNormSq_nonneg g)
        _ = e * (Lam * (g ⬝ᵥ g)) := by ring
    rcases he0.eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg hLam.le (vecNormSq_nonneg g)
    · exact le_of_mul_le_mul_left h2 h
  have hpar : (j - k *ᵥ g) ⬝ᵥ (s⁻¹ *ᵥ (j - k *ᵥ g)) ≤
      2 * (j ⬝ᵥ (s⁻¹ *ᵥ j)) + 2 * ((k *ᵥ g) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ g))) := by
    have h := hinv_nonneg (j + k *ᵥ g)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct] at h ⊢
    linarith
  have h0 : 0 ≤ g ⬝ᵥ (s *ᵥ g) := (mul_nonneg hlam.le (vecNormSq_nonneg g)).trans (hco g)
  change g ⬝ᵥ (s *ᵥ g) + (j - k *ᵥ g) ⬝ᵥ (s⁻¹ *ᵥ (j - k *ᵥ g)) ≤
    2 * Lam * (g ⬝ᵥ g) + 2 * lam⁻¹ * (j ⬝ᵥ j)
  linarith

theorem le_pairEnergy (hA : IsEllipticMatrix lam Lam A) (g j : Vec d) :
    lam / 2 * vecNormSq g + (2 * Lam)⁻¹ * vecNormSq j ≤ pairEnergy A (g, j) := by
  have hlam : 0 < lam := hA.1
  have hLam : 0 < Lam := lt_of_lt_of_le hA.1 hA.2.1
  obtain ⟨-, -, -, hnn, hCS⟩ := pairMatrix_algebra (coercive_pos hA)
  obtain ⟨hM, -⟩ := pairMatrix_algebra (coercive_pos hA)
  set X : BlockVec d := (g, j) with hX
  set Y : BlockVec d := ((2 * Lam)⁻¹ • j, (lam / 2) • g) with hY
  have hpair : blockVecDot X (swapPair Y) =
      lam / 2 * vecNormSq g + (2 * Lam)⁻¹ * vecNormSq j := by
    simp only [hX, hY, blockVecDot, swapPair, vecNormSq, vecDot_eq_dotProduct, dotProduct_smul,
      smul_eq_mul]
  have hEY : pairEnergy A Y ≤ lam / 2 * vecNormSq g + (2 * Lam)⁻¹ * vecNormSq j := by
    refine (pairEnergy_le hA _ _).trans (le_of_eq ?_)
    simp only [vecNormSq, vecDot_eq_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hcs : blockVecDot X (swapPair Y) ^ 2 ≤ pairEnergy A X * pairEnergy A Y := by
    obtain ⟨-, -, hMJM, -, -⟩ := pairMatrix_algebra (coercive_pos hA)
    set Z := swapPair (pairImage A Y) with hZ
    have h1 : blockVecDot X (swapPair Y) = pairBilin A X Z := by
      rw [← hM, hZ, hMJM]
    have h2 : pairEnergy A Z = pairEnergy A Y := by
      change pairBilin A Z Z = pairBilin A Y Y
      rw [← hM, ← hM, hZ, hMJM]
      simp only [blockVecDot, swapPair, vecDot_eq_dotProduct]
      rw [add_comm, dotProduct_comm _ Y.1, dotProduct_comm _ Y.2]
    rw [h1, ← h2]
    exact hCS X Z
  rw [hpair] at hcs
  set m := lam / 2 * vecNormSq g + (2 * Lam)⁻¹ * vecNormSq j with hm
  have hm0 : 0 ≤ m := add_nonneg (mul_nonneg (half_pos hlam).le (vecNormSq_nonneg g))
    (mul_nonneg (inv_nonneg.2 (by positivity)) (vecNormSq_nonneg j))
  have h2 : m * m ≤ m * pairEnergy A X := by
    calc m * m = m ^ 2 := by ring
      _ ≤ pairEnergy A X * pairEnergy A Y := hcs
      _ ≤ pairEnergy A X * m := mul_le_mul_of_nonneg_left hEY (hnn X)
      _ = _ := mul_comm _ _
  rcases hm0.eq_or_lt with h | h
  · rw [← h]; exact hnn X
  · exact le_of_mul_le_mul_left h2 h

end HDHC.F1
