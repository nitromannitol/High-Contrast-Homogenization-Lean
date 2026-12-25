module

public import HDHC.Bridge.Descendants
public import HDHC.Bridge.Response
public import HDHC.Defs.Cube.Surface
public import HDHC.Proofs.Cube.BlockForm
public import HDHC.Statements.Foundation.RescaledLaw
public import HDHC.Statements.Foundation.ResponseRescaling

/-!
# The assumptions in the units of Section 2

If `P` satisfies (P1)-(P3), then so does the law of `t (𝐚 - H)`, with the same `γ`, `K` and `Ψ`, the
matrix `E₀'` with `E₀'[(p, q)] = t E₀[(p, t⁻¹ q + H p)]`, and the random scale of the original
field.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

/-- The matrix of the form `(p, q) ↦ t E[(p, t⁻¹ q + H p)]`. -/
def rescaleBlock (t : ℝ) (H : Mat d) (E : BlockMat d) : BlockMat d where
  upperLeft := t • (E.upperLeft + E.upperRight * H + Hᵀ * E.lowerLeft + Hᵀ * E.lowerRight * H)
  upperRight := E.upperRight + Hᵀ * E.lowerRight
  lowerLeft := E.lowerLeft + E.lowerRight * H
  lowerRight := t⁻¹ • E.lowerRight

theorem blockForm_rescaleBlock {t : ℝ} (ht : 0 < t) (H : Mat d) (E : BlockMat d) (p q : Vec d) :
    blockForm (rescaleBlock t H E) (p, q) = t * blockForm E (p, t⁻¹ • q + matVecMul H p) := by
  have h1 : ∀ v : Vec d, p ⬝ᵥ Hᵀ *ᵥ v = (H *ᵥ p) ⬝ᵥ v := fun v => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
    rescaleBlock, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, h1, ← Matrix.mulVec_mulVec]
  field_simp
  ring

theorem isSymmetric_rescaleBlock (t : ℝ) (H : Mat d) {E : BlockMat d}
    (hE : IsSymmetricBlockMat E) : IsSymmetricBlockMat (rescaleBlock t H E) := by
  have h1 : E.upperLeftᵀ = E.upperLeft := by ext i j; exact hE (Sum.inl j) (Sum.inl i)
  have h2 : E.lowerRightᵀ = E.lowerRight := by ext i j; exact hE (Sum.inr j) (Sum.inr i)
  have h3 : E.upperRightᵀ = E.lowerLeft := by ext i j; exact hE (Sum.inl j) (Sum.inr i)
  have h4 : E.lowerLeftᵀ = E.upperRight := by ext i j; exact hE (Sum.inr j) (Sum.inl i)
  set F := rescaleBlock t H E with hF
  have g1 : F.upperLeftᵀ = F.upperLeft := by
    simp only [hF, rescaleBlock, transpose_smul, transpose_add, transpose_mul, transpose_transpose,
      h1, h2, h3, h4, Matrix.mul_assoc]
    abel_nf
  have g2 : F.lowerRightᵀ = F.lowerRight := by simp only [hF, rescaleBlock, transpose_smul, h2]
  have g3 : F.upperRightᵀ = F.lowerLeft := by
    simp only [hF, rescaleBlock, transpose_add, transpose_mul, transpose_transpose, h2, h3]
  rintro (i | i) (j | j)
  · exact congrFun (congrFun g1 j) i
  · exact congrFun (congrFun g3 j) i
  · exact (congrFun (congrFun g3 i) j).symm
  · exact congrFun (congrFun g2 j) i

theorem blockPosDef_rescaleBlock {t : ℝ} (ht : 0 < t) (H : Mat d) {E : BlockMat d}
    (hE : BlockPosDef E) : BlockPosDef (rescaleBlock t H E) := by
  rintro ⟨p, q⟩ hb
  rw [blockForm_rescaleBlock ht]
  refine mul_pos ht (hE _ fun h => hb ?_)
  have hp : p = 0 := congrArg Prod.fst h
  subst hp
  have h2 : t⁻¹ • q + matVecMul H 0 = 0 := congrArg Prod.snd h
  rw [matVecMul_eq_mulVec, Matrix.mulVec_zero, add_zero] at h2
  rw [(smul_eq_zero.1 h2).resolve_left (inv_pos.2 ht).ne']
  rfl

theorem rescaleCoeff_rescaleCoeff {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H)
    (hH' : IsSkewMat (-(t • H))) (a : CoeffSpace d) :
    rescaleCoeff t⁻¹ (inv_pos.2 ht) (-(t • H)) hH' (rescaleCoeff t ht H hH a) = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [rescaleCoeff_field t⁻¹ (inv_pos.2 ht) _ hH' (rescaleCoeff t ht H hH a),
    rescaleCoeff_field t ht H hH a] with x h1 h2
  refine h1.trans ?_
  rw [h2, sub_neg_eq_add, ← smul_add, sub_add_cancel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rfl

theorem rescaleCoeff_rescaleCoeff' {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H)
    (hH' : IsSkewMat (-(t • H))) (a : CoeffSpace d) :
    rescaleCoeff t ht H hH (rescaleCoeff t⁻¹ (inv_pos.2 ht) (-(t • H)) hH' a) = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [rescaleCoeff_field t ht H hH (rescaleCoeff t⁻¹ (inv_pos.2 ht) _ hH' a),
    rescaleCoeff_field t⁻¹ (inv_pos.2 ht) _ hH' a] with x h1 h2
  refine h1.trans ?_
  have h3 : ∀ A : Mat d, t • (t⁻¹ • (A - -(t • H)) - H) = A := fun A => by
    rw [sub_neg_eq_add, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      add_sub_cancel_right]
  rw [h2, h3]
  rfl

/-- (P1)-(P3) hold for the law of `t (𝐚 - H)`. -/
theorem SatisfiesP123.rescale [NeZero d] (hresc : RescaledLaw.Stmt) (hform : ResponseRescaling.Stmt)
    {P : Measure (CoeffSpace d)} {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ} {S : CoeffSpace d → ℝ}
    (h : SatisfiesP123 P E₀ γ K Ψ S) {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H) :
    ∃ S' : CoeffSpace d → ℝ, SatisfiesP123 (P.map (rescaleCoeff t ht H hH))
      (rescaleBlock t H E₀) γ K Ψ S' := by
  have hH' : IsSkewMat (-(t • H)) := by
    rw [IsSkewMat, transpose_neg, transpose_smul, hH, smul_neg]
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  have hprob := h.isProbabilityMeasure
  set f := rescaleCoeff t ht H hH with hf
  set g := rescaleCoeff t⁻¹ ht' (-(t • H)) hH' with hg
  have hgf : ∀ a, g (f a) = a := rescaleCoeff_rescaleCoeff ht hH hH'
  have hfg : ∀ a, f (g a) = a := rescaleCoeff_rescaleCoeff' ht hH hH'
  have hfm : Measurable f := (hresc d t ht H hH).1 Set.univ
  have hgm : Measurable g := (hresc d t⁻¹ ht' _ hH').1 Set.univ
  obtain ⟨h1, h2, -, -⟩ := (hresc d t ht H hH).2.2 P hprob
  have hback : (P.map f).map g = P := by
    rw [Measure.map_map hgm hfm, funext hgf (f := g ∘ f) (g := id), Measure.map_id]
  have hq : Measure.QuasiMeasurePreserving g (P.map f) P := ⟨hgm, hback.absolutelyContinuous⟩
  refine ⟨S ∘ g, (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 hprob, h1 h.stationary,
    h2 h.unitRange, ⟨isSymmetric_rescaleBlock t H h.coarse.E₀_isSymm,
      blockPosDef_rescaleBlock ht H h.coarse.E₀_posDef, h.coarse.γ_nonneg, h.coarse.γ_lt_one,
      h.coarse.one_lt_K, h.coarse.isGauge, h.coarse.measurable_S.comp hgm,
      fun a => h.coarse.S_nonneg _, fun τ hτ => ?_, ?_⟩⟩
  · have hmeas : MeasurableSet {a | τ < (S ∘ g) a} :=
      measurableSet_lt measurable_const (h.coarse.measurable_S.comp hgm)
    have hpre : f ⁻¹' {a | τ < (S ∘ g) a} = {a | τ < S a} := by
      ext a
      change τ < S (g (f a)) ↔ τ < S a
      rw [hgf]
    rw [measureReal_def, Measure.map_apply hfm hmeas, hpre]
    exact h.coarse.tail τ hτ
  · filter_upwards [hq.ae h.coarse.bound] with a ha m hm Q hQ b
    have hside : 0 < Q.side := hQ.side_pos (by simp only [centeredCube]; positivity)
    obtain ⟨p, q⟩ := b
    have h3 := ha m hm Q hQ (p, t⁻¹ • q + matVecMul H p)
    rw [blockForm_blockScale, blockForm_responseMatrix _ Q hside] at h3
    have h4 := hform d (g a) Q t ht H hH p q
    rw [← hf, hfg a] at h4
    rw [blockForm_blockScale, blockForm_rescaleBlock ht, blockForm_responseMatrix _ Q hside, h4]
    have h5 := mul_le_mul_of_nonneg_left h3 ht.le
    linarith

end

end HDHC
