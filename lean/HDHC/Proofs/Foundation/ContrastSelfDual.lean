module

public import HDHC.Statements.Foundation.ContrastSelfDual
public import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient

/-!
# The forms `G_V` have contrast one

Proof of `ContrastSelfDual.Stmt`: the minimum is one,
attained at `H = K`.
-/

public section

namespace HDHC

open Matrix

theorem ContrastSelfDual.proof : ContrastSelfDual.Stmt := by
  intro d _ G T K hG hT hK hform
  have hTd : IsUnit T.det := hT.det_pos.ne'.isUnit
  have hTnn : ∀ x : Vec d, 0 ≤ vecDot x (matVecMul T x) := fun x => by
    have h := hT.posSemidef.dotProduct_mulVec_nonneg x
    rwa [star_trivial] at h
  have hTp : ∀ x : Vec d, x ≠ 0 → 0 < vecDot x (matVecMul T x) := fun x hx => by
    have h := hT.dotProduct_mulVec_pos hx
    rwa [star_trivial] at h
  have hpos : BlockPosDef G := by
    rintro ⟨p, q⟩ hb
    rw [hform]
    have hTi : ∀ x : Vec d, 0 ≤ vecDot x (matVecMul T⁻¹ x) := fun x => by
      have h := hT.inv.posSemidef.dotProduct_mulVec_nonneg x
      rwa [star_trivial] at h
    by_cases hp : p = 0
    · subst hp
      have hq : q ≠ 0 := fun h => hb (by rw [h]; rfl)
      have h := hT.inv.dotProduct_mulVec_pos hq
      rw [star_trivial] at h
      have h0 : matVecMul K (0 : Vec d) = 0 := by
        rw [matVecMul_eq_mulVec, mulVec_zero]
      rw [h0, sub_zero]
      exact add_pos_of_nonneg_of_pos (hTnn 0) h
    · exact add_pos_of_pos_of_nonneg (hTp p hp) (hTi _)
  refine ⟨hpos, ?_⟩
  have hD : G.lowerRight = T⁻¹ := by
    have h1 := posDef_lowerRight hG hpos
    refine ext_of_mulVec_single fun j => ?_
    have key : ∀ q : Vec d, q ⬝ᵥ (G.lowerRight *ᵥ q) = q ⬝ᵥ (T⁻¹ *ᵥ q) := by
      intro q
      have h := hform 0 q
      rw [F4.blockForm_zero_left] at h
      simpa [vecDot_eq_dotProduct, matVecMul_eq_mulVec] using h
    have hsym : ∀ {M : Mat d}, M.PosDef → ∀ i k, M i k = M k i := fun {M} hM i k => by
      have h := congrFun (congrFun hM.isHermitian.eq k) i
      simpa using h
    have entry : ∀ (M : Mat d) (i k : Fin d),
        (Pi.single i 1 + Pi.single k 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single k 1)) =
          M i i + M i k + M k i + M k k := by
      intro M i k
      simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one,
        single_one_dotProduct, col_apply]
      ring
    have diag : ∀ i, G.lowerRight i i = T⁻¹ i i := fun i => by
      simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using key (Pi.single i 1)
    funext i
    simp only [mulVec_single_one, col_apply]
    have h := key (Pi.single i 1 + Pi.single j 1)
    rw [entry, entry, diag, diag, hsym h1 j i, hsym hT.inv j i] at h
    linarith
  have hDi : G.lowerRight⁻¹ = T := by rw [hD, nonsing_inv_nonsing_inv _ hTd]
  have hskew : ∀ (H : Mat d) (x : Vec d), blockForm G (x, matVecMul H x) =
      vecDot x (matVecMul T x) +
        vecDot (matVecMul H x - matVecMul K x) (matVecMul T⁻¹ (matVecMul H x - matVecMul K x)) :=
    fun H x => hform _ _
  have hK1 : F4.skewQuot G K ≤ 1 := by
    refine (F4.skewQuot_le_iff hG hpos K zero_le_one).2 fun x => ?_
    rw [hskew, hDi, sub_self, one_mul]
    simp [vecDot, matVecMul]
  refine le_antisymm ((F4.blockContrast_le_skewQuot G hK).trans hK1) ?_
  obtain ⟨H, hH, heq⟩ := F4.exists_skewQuot_eq hG hpos
  have h0 := blockContrast_nonneg G
  set e : Vec d := Pi.single 0 1
  have he0 : e ≠ 0 := by simp [e]
  have h1 := (F4.skewQuot_le_iff hG hpos H h0).1 heq.le e
  rw [hskew, hDi] at h1
  have h2 : 0 ≤ vecDot (matVecMul H e - matVecMul K e)
      (matVecMul T⁻¹ (matVecMul H e - matVecMul K e)) := by
    have h := hT.inv.posSemidef.dotProduct_mulVec_nonneg (matVecMul H e - matVecMul K e)
    rwa [star_trivial] at h
  have h3 := hTp e he0
  exact le_of_mul_le_mul_right (by linarith) h3

end HDHC
