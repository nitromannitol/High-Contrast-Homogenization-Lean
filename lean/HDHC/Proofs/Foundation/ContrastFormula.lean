module

public import HDHC.Statements.Foundation.ContrastFormula
public import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient

/-!
# The contrast as a minimum over loads

Proof of `ContrastFormula.Stmt`: two Rayleigh quotients.
-/

public section

namespace HDHC

open Matrix

variable {d : ℕ}

/-- `min_{p · q = 1} q · N q = (p · N⁻¹ p)⁻¹` for a positive definite `N` and `p ≠ 0`. -/
theorem F4.isLeast_form_constraint {E : BlockMat d} (hN : E.lowerRight.PosDef) {p : Vec d}
    (hp : p ≠ 0) : IsLeast {t | ∃ q : Vec d, vecDot p q = 1 ∧ t = blockForm E (0, q)}
      (vecDot p (matVecMul E.lowerRight⁻¹ p))⁻¹ := by
  simp only [F4.blockForm_zero_left, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  set N := E.lowerRight
  have hdet : IsUnit N.det := hN.det_pos.ne'.isUnit
  set c := p ⬝ᵥ (N⁻¹ *ᵥ p) with hc
  have hc0 : 0 < c := by
    have h := hN.inv.dotProduct_mulVec_pos hp
    rwa [star_trivial] at h
  have hsymm : Nᵀ = N := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hN.isHermitian
  have hNN : N *ᵥ (N⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcross : ∀ q : Vec d, (N⁻¹ *ᵥ p) ⬝ᵥ (N *ᵥ q) = p ⬝ᵥ q := by
    intro q
    rw [vecDot_mulVec_left, transpose_nonsing_inv, hsymm, mulVec_mulVec,
      nonsing_inv_mul _ hdet, one_mulVec]
  constructor
  · refine ⟨c⁻¹ • (N⁻¹ *ᵥ p), ?_, ?_⟩
    · rw [dotProduct_smul, smul_eq_mul, ← hc, inv_mul_cancel₀ hc0.ne']
    · rw [mulVec_smul, hNN, dotProduct_smul, smul_dotProduct, dotProduct_comm (N⁻¹ *ᵥ p), ← hc,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hc0.ne', mul_one]
  · rintro _ ⟨q, hq, rfl⟩
    have h := hN.posSemidef.dotProduct_mulVec_nonneg (q - c⁻¹ • (N⁻¹ *ᵥ p))
    have h1 : q ⬝ᵥ p = 1 := by rw [dotProduct_comm, hq]
    have h2 : (N⁻¹ *ᵥ p) ⬝ᵥ p = c := dotProduct_comm _ _
    simp only [star_trivial, mulVec_sub, mulVec_smul, hNN, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hcross, hq, h1, h2, smul_eq_mul] at h
    rw [inv_mul_cancel₀ hc0.ne'] at h
    linarith

theorem ContrastFormula.proof : ContrastFormula.Stmt := by
  intro d _ E hE hpos
  have hN := posDef_lowerRight hE hpos
  have hmin := fun p (hp : p ≠ (0 : Vec d)) => F4.isLeast_form_constraint hN hp
  have hc : ∀ p : Vec d, p ≠ 0 → 0 < vecDot p (matVecMul E.lowerRight⁻¹ p) := by
    intro p hp
    have h := hN.inv.dotProduct_mulVec_pos hp
    rwa [star_trivial] at h
  set T : Mat d → Set ℝ := fun H => {t | ∃ p : Vec d, p ≠ 0 ∧
    t = blockForm E (p, matVecMul H p) *
      sInf {s | ∃ q : Vec d, vecDot p q = 1 ∧ s = blockForm E (0, q)}} with hT
  have hle : ∀ (H : Mat d) (s : ℝ), 0 ≤ s → (F4.skewQuot E H ≤ s ↔ ∀ t ∈ T H, t ≤ s) := by
    intro H s hs
    rw [F4.skewQuot_le_iff hE hpos H hs]
    constructor
    · rintro h t ⟨p, hp, rfl⟩
      rw [(hmin p hp).csInf_eq, ← div_eq_mul_inv, div_le_iff₀ (hc p hp)]
      exact h p
    · intro h p
      by_cases hp : p = 0
      · subst hp
        simp [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul]
      · have h1 := h _ ⟨p, hp, rfl⟩
        rwa [(hmin p hp).csInf_eq, ← div_eq_mul_inv, div_le_iff₀ (hc p hp)] at h1
  have hbdd : ∀ H, BddAbove (T H) := fun H =>
    ⟨F4.skewQuot E H, (hle H _ (F4.skewQuot_nonneg E H)).1 le_rfl⟩
  have hne : ∀ H, (T H).Nonempty := fun H => by
    have h1 : (Pi.single 0 1 : Vec d) ≠ 0 := by
      simp
    exact ⟨_, _, h1, rfl⟩
  have hsup : ∀ H, sSup (T H) = F4.skewQuot E H := by
    intro H
    refine le_antisymm (csSup_le (hne H) ((hle H _ (F4.skewQuot_nonneg E H)).1 le_rfl)) ?_
    refine (hle H _ (Real.sSup_nonneg ?_)).2 fun t ht => le_csSup (hbdd H) ht
    rintro t ⟨p, hp, rfl⟩
    rw [(hmin p hp).csInf_eq]
    refine mul_nonneg ?_ (inv_nonneg.2 (hc p hp).le)
    exact (hpos _ fun h => hp (congrArg Prod.fst h)).le
  refine ⟨fun p hp => ⟨_, hmin p hp, rfl⟩, hbdd, ?_, ?_⟩
  · obtain ⟨H, hH, heq⟩ := F4.exists_skewQuot_eq hE hpos
    exact ⟨H, hH, heq.symm.trans (hsup H).symm⟩
  · rintro θ ⟨H, hH, rfl⟩
    exact (F4.blockContrast_le_skewQuot E hH).trans (hsup H).ge

end HDHC
