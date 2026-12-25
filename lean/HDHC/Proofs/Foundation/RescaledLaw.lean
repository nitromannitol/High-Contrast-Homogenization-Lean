module

public import HDHC.Statements.Foundation.RescaledLaw
public import HDHC.Bridge.Cubes
public import HDHC.Proofs.Foundation.ResponseRescaling
public import HDHC.Proofs.Foundation.ContrastRescaling

/-!
# Proof of `HDHC.RescaledLaw.Stmt`: the law of the field in the units of Section 2

The pairings of `t (𝐚 - H)` against tests are affine in those of `𝐚`, so the change of units is
measurable for every local σ-field. It has the inverse `𝐛 ↦ t⁻¹ (𝐛 + t H)`. The matrix `A(Q)`
changes by the linear map of `ContrastRescaling`, and so does its expectation.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace HDHC

namespace F1

variable {d : ℕ}

/-! ## The map on fields -/

private theorem integrable_pairing (a : CoeffSpace d) (e e' : Vec d) {φ : Vec d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable fun x => vecDot e' (matVecMul (a.field x) e) * φ x := by
  have h : ∀ i j, Integrable fun x => a.field x i j * φ x := fun i j =>
    (a.locallyIntegrable_entry i j).integrable_smul_right_of_hasCompactSupport hφ hc
  have e1 : (fun x => vecDot e' (matVecMul (a.field x) e) * φ x) =
      fun x => ∑ i, ∑ j, e' i * e j * (a.field x i j * φ x) := by
    funext x
    simp only [vecDot, matVecMul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).const_mul _

private theorem coeffPairing_rescale (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (e e' : Vec d) {φ : Vec d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (a : CoeffSpace d) :
    coeffPairing e e' φ (rescaleCoeff t ht H hH a) =
      t * coeffPairing e e' φ a - t * vecDot e' (matVecMul H e) * ∫ x, φ x := by
  have h1 : (fun x => vecDot e' (matVecMul ((rescaleCoeff t ht H hH a).field x) e) * φ x)
      =ᵐ[volume] fun x => t * (vecDot e' (matVecMul (a.field x) e) * φ x) -
        t * vecDot e' (matVecMul H e) * φ x := by
    filter_upwards [rescaleCoeff_field t ht H hH a] with x hx
    rw [hx]
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      dotProduct_smul, dotProduct_sub, smul_eq_mul]
    ring
  rw [coeffPairing, integral_congr_ae h1, integral_sub
    ((integrable_pairing a e e' hφ hc).const_mul _)
    ((hφ.integrable_of_hasCompactSupport hc).const_mul _),
    integral_const_mul, integral_const_mul, coeffPairing]

theorem measurable_rescaleCoeff_local (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (U : Set (Vec d)) :
    Measurable[coeffSigma d U, coeffSigma d U] (rescaleCoeff t ht H hH) := by
  refine @measurable_generateFrom _ _ (coeffSigma d U) _ _ ?_
  rintro s ⟨e, e', φ, hφ, u, hu, rfl⟩
  have h : Measurable[coeffSigma d U] fun a => coeffPairing e e' φ (rescaleCoeff t ht H hH a) := by
    simp only [coeffPairing_rescale t ht H hH e e' hφ.contDiff.continuous hφ.hasCompactSupport]
    exact ((measurable_coeffPairing_local e e' hφ).const_mul t).sub_const _
  exact h hu

private theorem rescaleCoeff_translate (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (z : Fin d → ℤ) (a : CoeffSpace d) :
    rescaleCoeff t ht H hH (translateCoeff z a) = translateCoeff z (rescaleCoeff t ht H hH a) := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have hmp := measurePreserving_add_right (volume : Measure (Vec d)) (intVec z)
  filter_upwards [rescaleCoeff_field t ht H hH (translateCoeff z a),
    translateField_ae z a.1, translateField_ae z (rescaleCoeff t ht H hH a).1,
    hmp.quasiMeasurePreserving.tendsto_ae (rescaleCoeff_field t ht H hH a)] with x h1 h2 h3 h4
  change (rescaleCoeff t ht H hH (translateCoeff z a)).field x =
    translateField z (rescaleCoeff t ht H hH a).1 x
  rw [h1, h3]
  change t • (translateField z a.1 x - H) = (rescaleCoeff t ht H hH a).field (x + intVec z)
  rw [h2, h4]
  rfl

private theorem isSkew_neg_smul {H : Mat d} (hH : IsSkewMat H) (t : ℝ) :
    IsSkewMat (-(t • H)) := by
  unfold IsSkewMat at *
  rw [Matrix.transpose_neg, Matrix.transpose_smul, hH, smul_neg]

private theorem rescaleCoeff_inverse {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s * t = 1)
    {H K : Mat d} (hH : IsSkewMat H) (hK : IsSkewMat K) (hKH : K = -(t • H)) (a : CoeffSpace d) :
    rescaleCoeff s hs K hK (rescaleCoeff t ht H hH a) = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [rescaleCoeff_field s hs K hK (rescaleCoeff t ht H hH a),
    rescaleCoeff_field t ht H hH a] with x h1 h2
  change (rescaleCoeff s hs K hK (rescaleCoeff t ht H hH a)).field x = a.field x
  rw [h1, h2, hKH, sub_neg_eq_add, ← smul_add, smul_smul, hst, one_smul, sub_add_cancel]

/-- The change of units as a measurable equivalence of the coefficient space. -/
private noncomputable def rescaleEquiv (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H) :
    CoeffSpace d ≃ᵐ CoeffSpace d where
  toFun := rescaleCoeff t ht H hH
  invFun := rescaleCoeff t⁻¹ (inv_pos.2 ht) (-(t • H)) (isSkew_neg_smul hH t)
  left_inv := rescaleCoeff_inverse _ ht (inv_mul_cancel₀ ht.ne') hH (isSkew_neg_smul hH t) rfl
  right_inv := rescaleCoeff_inverse ht _ (mul_inv_cancel₀ ht.ne') (isSkew_neg_smul hH t) hH
    (by rw [smul_neg, neg_neg, inv_smul_smul₀ ht.ne'])
  measurable_toFun := measurable_rescaleCoeff_local t ht H hH Set.univ
  measurable_invFun := measurable_rescaleCoeff_local t⁻¹ (inv_pos.2 ht) (-(t • H))
    (isSkew_neg_smul hH t) Set.univ

/-! ## Block matrices and their forms -/

private theorem blockForm_eq_dot (E : BlockMat d) (b : BlockVec d) :
    blockForm E b = Sum.elim b.1 b.2 ⬝ᵥ (blockFull E *ᵥ Sum.elim b.1 b.2) := by
  simp [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul, dotProduct, Matrix.mulVec,
    blockFull, blockMatEntry, Fintype.sum_sum_type]

private theorem entry_eq_polar {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (α β : BlockCoord d) :
    blockMatEntry E α β = (blockForm E (blockBasis α + blockBasis β) -
      blockForm E (blockBasis α) - blockForm E (blockBasis β)) / 2 := by
  have hb : ∀ γ : BlockCoord d, Sum.elim (blockBasis γ).1 (blockBasis γ).2 = Pi.single γ 1 := by
    rintro (i | i) <;> ext (j | j) <;> simp [blockBasis, Pi.single_apply]
  have hadd : ∀ x y : BlockVec d, Sum.elim (x + y).1 (x + y).2 =
      Sum.elim x.1 x.2 + Sum.elim y.1 y.2 := by
    intro x y
    ext (j | j) <;> rfl
  have hsymm : blockMatEntry E β α = blockMatEntry E α β := hE β α
  simp only [blockForm_eq_dot, hadd, hb, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, blockFull, Matrix.of_apply,
    hsymm]
  ring

section Expectation

variable {μ : Measure (CoeffSpace d)} {M : CoeffSpace d → BlockMat d}

private theorem integrable_blockForm
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) μ) (b : BlockVec d) :
    Integrable (fun a => blockForm (M a) b) μ := by
  simp only [blockForm_eq_dot, dotProduct, Matrix.mulVec, blockFull, Matrix.of_apply]
  exact integrable_finsetSum _ fun α _ =>
    (integrable_finsetSum _ fun β _ => (hM α β).mul_const _).const_mul _

private theorem blockForm_integral
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) μ) (b : BlockVec d) :
    blockForm (blockMatOf fun α β => ∫ a, blockMatEntry (M a) α β ∂μ) b =
      ∫ a, blockForm (M a) b ∂μ := by
  have he : ∀ α β, blockMatEntry (blockMatOf fun α β => ∫ a, blockMatEntry (M a) α β ∂μ) α β =
      ∫ a, blockMatEntry (M a) α β ∂μ := by
    rintro (i | i) (j | j) <;> rfl
  simp only [blockForm_eq_dot, dotProduct, Matrix.mulVec, blockFull, Matrix.of_apply, he]
  have hrow : ∀ α : BlockCoord d, Integrable (fun a =>
      ∑ β, blockMatEntry (M a) α β * Sum.elim b.1 b.2 β) μ := fun α =>
    integrable_finsetSum _ fun β _ => (hM α β).mul_const _
  rw [integral_finsetSum _ fun α _ => (hrow α).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun β _ => (hM α β).mul_const _]
  simp only [integral_mul_const]

end Expectation

/-! ## The expectation of `A(Q)` -/

private theorem responseMatrix_rescale (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (Q : Cube d) (hQ : 0 < Q.side) (a : CoeffSpace d) :
    responseMatrix Q.toSet (rescaleCoeff t ht H hH a).field =
      rescaleBlock t H (responseMatrix Q.toSet a.field) := by
  refine eq_of_blockForm_eq (isSymmetricBlockMat_responseMatrix _ Q hQ)
    (isSymmetric_rescaleBlock t H (isSymmetricBlockMat_responseMatrix a Q hQ)) ?_
  rintro ⟨p, q⟩
  rw [blockForm_responseMatrix _ Q hQ, blockForm_rescaleBlock ht.ne',
    blockForm_responseMatrix _ Q hQ]
  exact ResponseRescaling.proof d a Q t ht H hH p q

private theorem finiteResponse_map (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H)
    (P : Measure (CoeffSpace d)) (Q : Cube d) (hQ : 0 < Q.side)
    (h : HasFiniteResponse P Q.toSet) :
    HasFiniteResponse (P.map (rescaleCoeff t ht H hH)) Q.toSet ∧
      meanResponse (P.map (rescaleCoeff t ht H hH)) Q.toSet =
        rescaleBlock t H (meanResponse P Q.toSet) := by
  have hmap : ∀ g : CoeffSpace d → ℝ, ∫ a, g a ∂(P.map (rescaleCoeff t ht H hH)) =
      ∫ a, g (rescaleCoeff t ht H hH a) ∂P := fun g =>
    integral_map_equiv (μ := P) (rescaleEquiv t ht H hH) g
  have hform : ∀ (a : CoeffSpace d) (p q : Vec d),
      blockForm (responseMatrix Q.toSet (rescaleCoeff t ht H hH a).field) (p, q) =
        t * blockForm (responseMatrix Q.toSet a.field) (p, t⁻¹ • q + matVecMul H p) := by
    intro a p q
    rw [responseMatrix_rescale t ht H hH Q hQ, blockForm_rescaleBlock ht.ne']
  have hint : ∀ α β, Integrable (fun a => blockMatEntry
      (responseMatrix Q.toSet (rescaleCoeff t ht H hH a).field) α β) P := by
    intro α β
    have hf : ∀ b : BlockVec d, Integrable (fun a =>
        blockForm (responseMatrix Q.toSet (rescaleCoeff t ht H hH a).field) b) P := by
      rintro ⟨p, q⟩
      simp only [hform]
      exact (integrable_blockForm h.integrable _).const_mul t
    simp only [entry_eq_polar (isSymmetricBlockMat_responseMatrix _ Q hQ)]
    exact (((hf _).sub (hf _)).sub (hf _)).div_const 2
  have hint' : ∀ α β, Integrable (fun a => blockMatEntry (responseMatrix Q.toSet a.field) α β)
      (P.map (rescaleCoeff t ht H hH)) := fun α β =>
    (integrable_map_equiv (μ := P) (rescaleEquiv t ht H hH)
      (fun a => blockMatEntry (responseMatrix Q.toSet a.field) α β)).2 (hint α β)
  have hsymm : IsSymmetricBlockMat (meanResponse (P.map (rescaleCoeff t ht H hH)) Q.toSet) := by
    have he : ∀ α β, blockMatEntry (meanResponse (P.map (rescaleCoeff t ht H hH)) Q.toSet) α β =
        ∫ a, blockMatEntry (responseMatrix Q.toSet a.field) α β
          ∂(P.map (rescaleCoeff t ht H hH)) := by
      rintro (i | i) (j | j) <;> rfl
    intro α β
    rw [he, he]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
      isSymmetricBlockMat_responseMatrix a Q hQ α β)
  have heq : meanResponse (P.map (rescaleCoeff t ht H hH)) Q.toSet =
      rescaleBlock t H (meanResponse P Q.toSet) := by
    refine eq_of_blockForm_eq hsymm (isSymmetric_rescaleBlock t H h.isSymm) ?_
    rintro ⟨p, q⟩
    rw [blockForm_rescaleBlock ht.ne', meanResponse, meanResponse, blockForm_integral hint',
      blockForm_integral h.integrable, hmap, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => hform a p q)
  exact ⟨⟨hint', hsymm, heq ▸ posDef_rescaleBlock ht H h.posDef⟩, heq⟩

end F1

theorem RescaledLaw.proof : RescaledLaw.Stmt := by
  intro d _ t ht H hH
  have hm : ∀ U : Set (Vec d),
      Measurable[coeffSigma d U, coeffSigma d U] (rescaleCoeff t ht H hH) :=
    F1.measurable_rescaleCoeff_local t ht H hH
  have hR : Measurable (rescaleCoeff t ht H hH) := hm Set.univ
  refine ⟨hm, F1.rescaleCoeff_translate t ht H hH, fun P hP => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro hstat z
    have hcomm : translateCoeff z ∘ rescaleCoeff t ht H hH =
        rescaleCoeff t ht H hH ∘ translateCoeff z :=
      funext fun a => (F1.rescaleCoeff_translate t ht H hH z a).symm
    rw [Measure.map_map (measurable_translateCoeff z) hR, hcomm,
      ← Measure.map_map hR (measurable_translateCoeff z), hstat z]
  · intro hunit U V hU hV hsep
    rw [Indep_iff]
    intro s u hs hu
    have hs' := coeffSigma_le U s hs
    have hu' := coeffSigma_le V u hu
    rw [Measure.map_apply hR (hs'.inter hu'), Measure.map_apply hR hs',
      Measure.map_apply hR hu', Set.preimage_inter]
    exact (Indep_iff _ _ _).1 (hunit U V hU hV hsep) _ _ (hm U hs) (hm V hu)
  · intro Q hQ h
    exact (F1.finiteResponse_map t ht H hH P Q hQ h).1
  · intro L hL h
    have hL' : 0 < (centeredCube d (L : ℝ)).side := Nat.cast_pos.2 hL
    rw [sampleContrast, sampleContrast, (F1.finiteResponse_map t ht H hH P _ hL' h).2]
    exact F1.blockContrast_rescaleBlock ht hH h.isSymm h.posDef

end HDHC
