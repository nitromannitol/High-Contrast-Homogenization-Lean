module

public import HDHC.Statements.Foundation.NormalizedBound
public import HDHC.Statements.Foundation.ResponseRescaling
public import HDHC.Proofs.Foundation.RelNormLoewner
public import HDHC.Bridge.Response

/-!
# The bound (2.1)

Proof of `NormalizedBound.Stmt` from `ResponseRescaling.Stmt`, equation (2.1): the weight bounds
`A(Q')` by `h r^{-γ} E₀`, and a squared triangle inequality bounds `E₀` at the rescaled load.
-/

public section

open MeasureTheory

namespace HDHC

open Matrix

variable {d : ℕ}

private theorem descendant_side_pos {Q Q' : Cube d} (h : IsTriadicDescendant Q Q')
    (hQ : 0 < Q.side) : 0 < Q'.side := by
  induction h with
  | refl => exact hQ
  | third _ e ih => simp only [Cube.third]; positivity

/-- From the weight of a cube to the forms of its descendants, on one sample. -/
private theorem form_le_of_cellWeight_le {E₀ : BlockMat d} (hs : IsSymmetricBlockMat E₀)
    (hp : BlockPosDef E₀) {γ h : ℝ} {Q : Cube d} {a : CoeffSpace d} (hQ : 0 < Q.side)
    (hw : cellWeight E₀ γ Q a ≤ ENNReal.ofReal h) {Q' : Cube d}
    (hd : IsTriadicDescendant Q Q') (b : BlockVec d) :
    0 ≤ h ∧ blockForm (responseMatrix Q'.toSet a.field) b ≤
      h * Q'.side ^ (-γ) * blockForm E₀ b := by
  have hr := descendant_side_pos hd hQ
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal h := (le_max_left _ _).trans hw
  have hh : 1 ≤ h := by simpa using h1
  have h2 : ENNReal.ofReal (Q'.side ^ γ * blockRelNorm (responseMatrix Q'.toSet a.field) E₀) ≤
      ENNReal.ofReal h := by
    refine le_trans ?_ ((le_max_right _ _).trans hw)
    exact le_iSup₂ (f := fun (Q' : Cube d) (_ : IsTriadicDescendant Q Q') =>
      ENNReal.ofReal (Q'.side ^ γ * blockRelNorm (responseMatrix Q'.toSet a.field) E₀)) Q' hd
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
  have hrγ : 0 < Q'.side ^ γ := Real.rpow_pos_of_pos hr _
  refine ⟨by linarith, (RelNormLoewner.proof d _ E₀
    (isSymmetricBlockMat_responseMatrix a Q' hr) (fun b => ?_) hs hp _ (by positivity)).1 ?_ b⟩
  · by_cases hb : b = 0
    · subst hb; simp [blockForm, blockVecDot, vecDot]
    · exact (blockPosDef_responseMatrix a Q' hr b hb).le
  · rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀ hrγ]; linarith

/-- The squared triangle inequality for the form of `E₀` at a rescaled load. -/
private theorem blockForm_rescaled_le {E₀ : BlockMat d} (hs : IsSymmetricBlockMat E₀)
    (hp : BlockPosDef E₀) (H₀ : Mat d) (t : ℝ) (p q : Vec d) :
    blockForm E₀ (p, t⁻¹ • q + matVecMul H₀ p) ≤
      2 * vecDot p (matVecMul (skewShift E₀ H₀) p) +
        2 * (t⁻¹ ^ 2 * vecDot q (matVecMul E₀.lowerRight q)) := by
  have hN := posDef_lowerRight hs hp
  have hdet : IsUnit E₀.lowerRight.det := hN.det_pos.ne'.isUnit
  have hB := (posDef_schurB hs hp).posSemidef.dotProduct_mulVec_nonneg p
  have hP := hN.posSemidef.dotProduct_mulVec_nonneg
    (t⁻¹ • q - (H₀ *ᵥ p - schurM E₀ *ᵥ p))
  have hsh : vecDot p (matVecMul (skewShift E₀ H₀) p) = vecDot p (matVecMul (schurB E₀) p) +
      vecDot (H₀ *ᵥ p - schurM E₀ *ᵥ p)
        (matVecMul E₀.lowerRight (H₀ *ᵥ p - schurM E₀ *ᵥ p)) := by
    have e : (H₀ *ᵥ p - schurM E₀ *ᵥ p) = -((schurM E₀ - H₀) *ᵥ p) := by
      rw [Matrix.sub_mulVec]; abel
    rw [e]
    simp only [skewShift, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.add_mulVec,
      dotProduct_add, Matrix.mulVec_neg, neg_dotProduct_neg, ← Matrix.mulVec_mulVec]
    rw [vecDot_mulVec_left]
  rw [blockForm_eq_schur hs hdet, hsh]
  have e2 : t⁻¹ • q + matVecMul H₀ p - matVecMul (schurM E₀) p =
      t⁻¹ • q + (H₀ *ᵥ p - schurM E₀ *ᵥ p) := by
    simp only [matVecMul_eq_mulVec]; abel
  rw [e2]
  set w := H₀ *ᵥ p - schurM E₀ *ᵥ p
  simp only [star_trivial, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hB hP ⊢
  nlinarith

theorem NormalizedBound.proof_of (hS : ResponseRescaling.Stmt) : NormalizedBound.Stmt := by
  intro d _ E₀ γ H₀ hs hp hH ht Q a h hQ hw Q' hd b
  have hr := descendant_side_pos hd hQ
  obtain ⟨p, q⟩ := b
  set t := balanceFactor E₀ with htd
  obtain ⟨hh, hA⟩ := form_le_of_cellWeight_le hs hp hQ hw hd (p, t⁻¹ • q + matVecMul H₀ p)
  rw [blockForm_responseMatrix _ _ hr, hS d a Q' t ht H₀ hH.1 p q]
  rw [blockForm_responseMatrix _ _ hr] at hA
  have hN := posDef_lowerRight hs hp
  have hL := (opNorm_le_iff (posSemidef_skewShift hs hp H₀) (opNorm_nonneg _)).1 le_rfl p
  have hn := (opNorm_le_iff hN.posSemidef (opNorm_nonneg _)).1 le_rfl q
  rw [hH.2] at hL
  have key := blockForm_rescaled_le hs hp H₀ t p q
  have hLp : 0 ≤ referenceLambda E₀ := referenceLambda_nonneg E₀
  set Λ := referenceLambda E₀ with hΛ
  set n := opNorm E₀.lowerRight with hnn
  have ht2 : t = √(n / Λ) := rfl
  have hq : 0 < n / Λ := Real.sqrt_pos.1 ht
  have hΛ0 : 0 < Λ := lt_of_le_of_ne hLp fun h0 => by rw [← h0] at hq; simp at hq
  have hn0 : 0 < n := by have := mul_pos hq hΛ0; rwa [div_mul_cancel₀ _ hΛ0.ne'] at this
  have hsq : t ^ 2 = n / Λ := by rw [ht2]; exact Real.sq_sqrt hq.le
  have hD : √(4 * referenceContrast E₀) = 2 * (t * Λ) := by
    rw [show 4 * referenceContrast E₀ = (2 * (t * Λ)) ^ 2 by
      rw [mul_pow, mul_pow, hsq, referenceContrast, ← hΛ, ← hnn]; field_simp; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hD2 : t * t⁻¹ ^ 2 * n = t * Λ := by
    have : n = t ^ 2 * Λ := by rw [hsq]; field_simp
    rw [this]; field_simp
  have hc : 0 ≤ h * Q'.side ^ (-γ) := mul_nonneg hh (Real.rpow_nonneg hr.le _)
  have h5 : t * blockForm E₀ (p, t⁻¹ • q + matVecMul H₀ p) ≤
      2 * (t * Λ) * (vecNormSq p + vecNormSq q) := by
    calc _ ≤ t * (2 * (Λ * vecNormSq p) + 2 * (t⁻¹ ^ 2 * (n * vecNormSq q))) := by
          refine mul_le_mul_of_nonneg_left (key.trans ?_) ht.le
          gcongr
      _ = 2 * (t * Λ) * vecNormSq p + 2 * (t * t⁻¹ ^ 2 * n) * vecNormSq q := by ring
      _ = _ := by rw [hD2]; ring
  rw [hD]
  calc _ ≤ t * (h * Q'.side ^ (-γ) * blockForm E₀ (p, t⁻¹ • q + matVecMul H₀ p)) :=
        mul_le_mul_of_nonneg_left hA ht.le
    _ = h * Q'.side ^ (-γ) * (t * blockForm E₀ (p, t⁻¹ • q + matVecMul H₀ p)) := by ring
    _ ≤ h * Q'.side ^ (-γ) * (2 * (t * Λ) * (vecNormSq p + vecNormSq q)) :=
        mul_le_mul_of_nonneg_left h5 hc
    _ = _ := by ring

end HDHC
