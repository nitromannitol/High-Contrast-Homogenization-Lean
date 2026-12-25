module

public import HDHC.Statements.Foundation.CellWeightMoments
public import HDHC.Statements.Foundation.FiniteResponse
public import HDHC.Proofs.Foundation.FiniteResponse.RelNorm

/-!
# Proof of `FiniteResponse.Stmt` from `ResponseMeasurable.Stmt` and `CellWeightMoments.Stmt`

The first moment of the weight of the unit cell bounds `𝔼 A(Q_1)`; `MeanSubadditive` passes to
`Q_L`.
-/

public section

open MeasureTheory

namespace HDHC

theorem FiniteResponse.proof_of (hm : ResponseMeasurable.Stmt) (hw : CellWeightMoments.Stmt) :
    FiniteResponse.Stmt := by
  intro d _ P E₀ γ K Ψ S hP L hL
  have _ := hP.isProbabilityMeasure
  refine (MeanSubadditive.proof_of hm d P hP.isProbabilityMeasure hP.stationary ?_ L hL).1
  set Q : Cube d := centeredCube d 1 with hQdef
  have hQ : 0 < Q.side := one_pos
  have hE := hP.coarse
  obtain ⟨C₀, hC⟩ := hw γ hE.γ_nonneg hE.γ_lt_one 1 one_pos
  obtain ⟨hmom, hfin⟩ := hC K hE.one_lt_K d P E₀ Ψ S hP
  have hcell : unitCell (0 : Fin d → ℤ) = Q := by
    ext <;> simp [hQdef, unitCell, intVec, centeredCube]
  have hH : ∫⁻ a, cellWeight E₀ γ Q a ∂P < ⊤ := by
    have h := hmom 0
    simp only [ENNReal.rpow_one, hcell] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  -- the form on the unit cell is at most the weight times the reference form
  have hbound : ∀ b : BlockVec d, ∀ᵐ a ∂P,
      ENNReal.ofReal (responseForm Q.toSet a.field b) ≤
        cellWeight E₀ γ Q a * ENNReal.ofReal (blockForm E₀ b) := by
    intro b
    refine Filter.Eventually.of_forall fun a => ?_
    have h0 : 0 ≤ blockForm E₀ b := by
      by_cases hb : b = 0
      · simp [hb, blockForm, blockVecDot, vecDot]
      · exact (hE.E₀_posDef b hb).le
    have hnorm : ENNReal.ofReal (blockRelNorm (responseMatrix Q.toSet a.field) E₀) ≤
        cellWeight E₀ γ Q a := by
      refine le_trans ?_ (le_max_right _ _)
      refine le_iSup₂_of_le Q IsTriadicDescendant.refl (le_of_eq ?_)
      rw [show Q.side = 1 from rfl, Real.one_rpow, one_mul]
    have hle := FiniteResponse.blockForm_le_relNorm (responseMatrix Q.toSet a.field)
      hE.E₀_isSymm hE.E₀_posDef b
    rw [blockForm_responseMatrix a Q hQ] at hle
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_mul' h0]
    exact mul_le_mul_left hnorm _
  have hint : ∀ b : BlockVec d,
      Integrable (fun a : CoeffSpace d => responseForm Q.toSet a.field b) P := by
    intro b
    have hmeas : Measurable fun a : CoeffSpace d => responseForm Q.toSet a.field b := by
      have he : ∀ i j, Measurable fun a : CoeffSpace d =>
          blockMatEntry (responseMatrix Q.toSet a.field) i j :=
        fun i j => (hm d Q hQ i j).mono (coeffSigma_le _) le_rfl
      simp only [← blockForm_responseMatrix _ Q hQ, MeanSubadditive.blockForm_eq_sum]
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((he i j).const_mul _).mul_const _
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun a =>
      MeanSubadditive.responseForm_nonneg a Q hQ b)]
    refine (lintegral_mono_ae (hbound b)).trans_lt ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top hH ENNReal.ofReal_lt_top
  exact MeanSubadditive.hasFiniteResponse Q hQ hint

end HDHC
