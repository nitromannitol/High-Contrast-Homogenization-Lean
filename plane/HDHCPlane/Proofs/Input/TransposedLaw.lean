import HDHC.Proofs.Foundation.ContrastOrder
import HDHC.Proofs.Foundation.ContrastRescaling
import HDHC.Bridge.Cubes
import HDHC.Bridge.Descendants
import HDHC.Bridge.Response
import HDHCPlane.Statements.Input.TransposedLaw

/-!
# The law of the transposed field

Target `HDHC.Plane.TransposedLaw.Stmt`. The pairings of `𝐚ᵀ` are those of `𝐚` with the two vectors
exchanged, so `𝐚 ↦ 𝐚ᵀ` is measurable for every local σ-field, and it is an involution. The matrix
`A(Q; 𝐚ᵀ)` is `T A(Q; 𝐚) T`, and the reflection `H ↦ -H` of the skew matrices shows that the two
contrasts do not change. The pattern is that of `HDHC/Proofs/Foundation/RescaledLaw.lean`.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace HDHC.Plane

variable {d : ℕ}

/-! ## The map on fields -/

theorem P4.coeffPairing_transpose (e e' : Vec d) (φ : Vec d → ℝ) (a : CoeffSpace d) :
    coeffPairing e e' φ (transposeCoeff a) = coeffPairing e' e φ a := by
  refine integral_congr_ae ?_
  filter_upwards [transposeCoeff_field a] with x hx
  rw [hx]
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_transpose]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]

theorem P4.measurable_transposeCoeff_local (U : Set (Vec d)) :
    Measurable[coeffSigma d U, coeffSigma d U] (transposeCoeff (d := d)) := by
  refine @measurable_generateFrom _ _ (coeffSigma d U) _ _ ?_
  rintro s ⟨e, e', φ, hφ, u, hu, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨e', e, φ, hφ, u, hu, ?_⟩
  ext a
  simp only [Set.mem_preimage, P4.coeffPairing_transpose]

theorem P4.transposeCoeff_translateCoeff (z : Fin d → ℤ) (a : CoeffSpace d) :
    transposeCoeff (translateCoeff z a) = translateCoeff z (transposeCoeff a) := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have hmp := measurePreserving_add_right (volume : Measure (Vec d)) (intVec z)
  filter_upwards [transposeCoeff_field (translateCoeff z a),
    translateField_ae z a.1, translateField_ae z (transposeCoeff a).1,
    hmp.quasiMeasurePreserving.tendsto_ae (transposeCoeff_field a)] with x h1 h2 h3 h4
  change (transposeCoeff (translateCoeff z a)).field x =
    translateField z (transposeCoeff a).1 x
  rw [h1, h3]
  change (translateField z a.1 x).transpose = (transposeCoeff a).field (x + intVec z)
  rw [h2, h4]
  rfl

/-- Transposition as a measurable equivalence of the coefficient space. -/
noncomputable def P4.transposeEquiv : CoeffSpace d ≃ᵐ CoeffSpace d where
  toFun := transposeCoeff
  invFun := transposeCoeff
  left_inv := transposeCoeff_transposeCoeff
  right_inv := transposeCoeff_transposeCoeff
  measurable_toFun := P4.measurable_transposeCoeff_local Set.univ
  measurable_invFun := P4.measurable_transposeCoeff_local Set.univ

theorem P4.measurable_transposeCoeff : Measurable (transposeCoeff (d := d)) :=
  P4.measurable_transposeCoeff_local Set.univ

/-! ## The reflected block matrix -/

theorem P4.blockMat_ext {A B : BlockMat d} (h : ∀ α β, blockMatEntry A α β = blockMatEntry B α β) :
    A = B := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  obtain ⟨b1, b2, b3, b4⟩ := B
  congr 1
  · ext i j; exact h (Sum.inl i) (Sum.inl j)
  · ext i j; exact h (Sum.inl i) (Sum.inr j)
  · ext i j; exact h (Sum.inr i) (Sum.inl j)
  · ext i j; exact h (Sum.inr i) (Sum.inr j)

/-- The sign of a coordinate of `ℝ^{2d}` under `(p, q) ↦ (p, -q)`. -/
private def flipSign : BlockCoord d → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

private theorem blockMatEntry_flipBlock (E : BlockMat d) (α β : BlockCoord d) :
    blockMatEntry (flipBlock E) α β = flipSign α * flipSign β * blockMatEntry E α β := by
  rcases α with i | i <;> rcases β with j | j <;> simp [blockMatEntry, flipBlock, flipSign]

theorem P4.blockForm_flipBlock (E : BlockMat d) (p q : Vec d) :
    blockForm (flipBlock E) (p, q) = blockForm E (p, -q) := by
  simp only [blockForm, blockVecDot, blockMatVecMul, flipBlock, vecDot_eq_dotProduct,
    matVecMul_eq_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_add, neg_dotProduct,
    dotProduct_neg]
  ring

theorem P4.isSymmetricBlockMat_flipBlock {E : BlockMat d} (hE : IsSymmetricBlockMat E) :
    IsSymmetricBlockMat (flipBlock E) := fun α β => by
  rw [blockMatEntry_flipBlock, blockMatEntry_flipBlock, hE α β, mul_comm (flipSign α)]

theorem P4.blockPosDef_flipBlock {E : BlockMat d} (hE : BlockPosDef E) :
    BlockPosDef (flipBlock E) := by
  rintro ⟨p, q⟩ hb
  rw [P4.blockForm_flipBlock]
  refine hE _ fun h => hb ?_
  have hp : p = 0 := congrArg Prod.fst h
  have hq : -q = 0 := congrArg Prod.snd h
  rw [hp, neg_eq_zero.1 hq]
  rfl

private theorem skewShift_flipBlock (E : BlockMat d) (H : Mat d) :
    skewShift (flipBlock E) H = skewShift E (-H) := by
  have hM : schurM (flipBlock E) = -schurM E := by simp [schurM, flipBlock]
  have hB : schurB (flipBlock E) = schurB E := by
    rw [schurB, schurB, hM]
    simp [flipBlock]
  have h : -schurM E - H = -(schurM E - -H) := by abel
  rw [skewShift, skewShift, hB, hM, h, Matrix.transpose_neg]
  simp only [flipBlock, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem setOf_skew_flipBlock (E : BlockMat d) (f : Mat d → ℝ) :
    {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧ t = f (skewShift (flipBlock E) H)} =
      {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧ t = f (skewShift E H)} := by
  have hneg : ∀ H : Mat d, IsSkewMat H → IsSkewMat (-H) := fun H hH => by
    unfold IsSkewMat at *
    rw [Matrix.transpose_neg, hH]
  ext t
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact ⟨-H, hneg H hH, by rw [skewShift_flipBlock]⟩
  · rintro ⟨H, hH, rfl⟩
    exact ⟨-H, hneg H hH, by rw [skewShift_flipBlock, neg_neg]⟩

theorem P4.referenceContrast_flipBlock (E : BlockMat d) :
    referenceContrast (flipBlock E) = referenceContrast E := by
  rw [referenceContrast, referenceContrast, referenceLambda, referenceLambda,
    setOf_skew_flipBlock E opNorm]
  rfl

theorem P4.blockContrast_flipBlock (E : BlockMat d) :
    blockContrast (flipBlock E) = blockContrast E := by
  rw [blockContrast, blockContrast]
  exact congrArg sInf (setOf_skew_flipBlock E fun M =>
    opNorm (psdSqrt E.lowerRight * M * psdSqrt E.lowerRight))

/-! ## `A(Q)` and its expectation -/

theorem P4.responseMatrix_transpose (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side) :
    responseMatrix Q.toSet (transposeCoeff a).field =
      flipBlock (responseMatrix Q.toSet a.field) := by
  refine F1.eq_of_blockForm_eq (isSymmetricBlockMat_responseMatrix _ Q hQ)
    (P4.isSymmetricBlockMat_flipBlock (isSymmetricBlockMat_responseMatrix a Q hQ)) ?_
  rintro ⟨p, q⟩
  rw [P4.blockForm_flipBlock, blockForm_responseMatrix _ Q hQ,
    responseForm_congr_ae (ae_restrict_of_ae (transposeCoeff_field a)),
    responseForm_transpose, ← blockForm_responseMatrix a Q hQ]

private theorem finiteResponse_transpose {P : Measure (CoeffSpace d)} {Q : Cube d}
    (hQ : 0 < Q.side) (h : HasFiniteResponse P Q.toSet) :
    HasFiniteResponse (P.map transposeCoeff) Q.toSet ∧
      meanResponse (P.map transposeCoeff) Q.toSet = flipBlock (meanResponse P Q.toSet) := by
  have hpt : ∀ (a : CoeffSpace d) (α β : BlockCoord d),
      blockMatEntry (responseMatrix Q.toSet (transposeCoeff a).field) α β =
        flipSign α * flipSign β * blockMatEntry (responseMatrix Q.toSet a.field) α β :=
    fun a α β => by
      rw [P4.responseMatrix_transpose a Q hQ, blockMatEntry_flipBlock]
  have hint : ∀ α β, Integrable (fun a => blockMatEntry (responseMatrix Q.toSet a.field) α β)
      (P.map transposeCoeff) := by
    intro α β
    refine (integrable_map_equiv (μ := P) P4.transposeEquiv
      (fun a => blockMatEntry (responseMatrix Q.toSet a.field) α β)).2 ?_
    change Integrable (fun a =>
      blockMatEntry (responseMatrix Q.toSet (transposeCoeff a).field) α β) P
    simp only [hpt]
    exact (h.integrable α β).const_mul _
  have hentry : ∀ α β, blockMatEntry (meanResponse (P.map transposeCoeff) Q.toSet) α β =
      blockMatEntry (flipBlock (meanResponse P Q.toSet)) α β := by
    intro α β
    have he : ∀ μ : Measure (CoeffSpace d), blockMatEntry (meanResponse μ Q.toSet) α β =
        ∫ a, blockMatEntry (responseMatrix Q.toSet a.field) α β ∂μ := by
      intro μ
      rcases α with i | i <;> rcases β with j | j <;> rfl
    rw [blockMatEntry_flipBlock, he, he, ← integral_const_mul]
    refine (integral_map_equiv (μ := P) P4.transposeEquiv _).trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => hpt a α β)
  have heq : meanResponse (P.map transposeCoeff) Q.toSet = flipBlock (meanResponse P Q.toSet) :=
    P4.blockMat_ext hentry
  refine ⟨⟨hint, ?_, ?_⟩, heq⟩
  · rw [heq]
    exact P4.isSymmetricBlockMat_flipBlock h.isSymm
  · rw [heq]
    exact P4.blockPosDef_flipBlock h.posDef

/-! ## (P1), (P2), (P3) -/

private theorem satisfiesP123_transpose {P : Measure (CoeffSpace d)} [NeZero d]
    {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ} {S : CoeffSpace d → ℝ}
    (h : SatisfiesP123 P E₀ γ K Ψ S) :
    SatisfiesP123 (P.map transposeCoeff) (flipBlock E₀) γ K Ψ (S ∘ transposeCoeff) := by
  have hR : Measurable (transposeCoeff (d := d)) := P4.measurable_transposeCoeff
  have hprob := h.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 hprob, ?_, ?_,
    ⟨P4.isSymmetricBlockMat_flipBlock h.coarse.E₀_isSymm,
      P4.blockPosDef_flipBlock h.coarse.E₀_posDef, h.coarse.γ_nonneg, h.coarse.γ_lt_one,
      h.coarse.one_lt_K, h.coarse.isGauge, h.coarse.measurable_S.comp hR,
      fun a => h.coarse.S_nonneg _, fun τ hτ => ?_, ?_⟩⟩
  · intro z
    have hcomm : translateCoeff z ∘ transposeCoeff =
        transposeCoeff ∘ translateCoeff (d := d) z :=
      funext fun a => (P4.transposeCoeff_translateCoeff z a).symm
    rw [Measure.map_map (measurable_translateCoeff z) hR, hcomm,
      ← Measure.map_map hR (measurable_translateCoeff z), h.stationary z]
  · intro U V hU hV hsep
    rw [Indep_iff]
    intro s u hs hu
    have hs' := coeffSigma_le U s hs
    have hu' := coeffSigma_le V u hu
    rw [Measure.map_apply hR (hs'.inter hu'), Measure.map_apply hR hs',
      Measure.map_apply hR hu', Set.preimage_inter]
    exact (Indep_iff _ _ _).1 (h.unitRange U V hU hV hsep) _ _
      (P4.measurable_transposeCoeff_local U hs) (P4.measurable_transposeCoeff_local V hu)
  · have hpre : transposeCoeff ⁻¹' {a | τ < (S ∘ transposeCoeff) a} =
        {a : CoeffSpace d | τ < S a} := by
      ext a
      change τ < S (transposeCoeff (transposeCoeff a)) ↔ τ < S a
      rw [transposeCoeff_transposeCoeff]
    have hmap := P4.transposeEquiv.map_apply (μ := P) {a | τ < (S ∘ transposeCoeff) a}
    change (P.map transposeCoeff) _ = P (transposeCoeff ⁻¹' _) at hmap
    rw [measureReal_def, hmap, hpre]
    exact h.coarse.tail τ hτ
  · refine (P4.transposeEquiv.measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [h.coarse.bound] with a ha m hm Q hQ b
    change S (transposeCoeff (transposeCoeff a)) ≤ _ at hm
    rw [transposeCoeff_transposeCoeff] at hm
    change blockForm (responseMatrix Q.toSet (transposeCoeff a).field) b ≤ _
    have hside : 0 < Q.side := hQ.side_pos (by simp only [centeredCube]; positivity)
    obtain ⟨p, q⟩ := b
    have h3 := ha m hm Q hQ (p, -q)
    rw [F4.blockForm_blockScale] at h3 ⊢
    rw [P4.responseMatrix_transpose a Q hside, P4.blockForm_flipBlock, P4.blockForm_flipBlock]
    exact h3

theorem TransposedLaw.proof : TransposedLaw.Stmt := by
  intro d _
  refine ⟨P4.measurable_transposeCoeff_local, P4.transposeCoeff_translateCoeff, fun P _ =>
    ⟨fun E₀ γ K Ψ S h => ⟨satisfiesP123_transpose h, P4.referenceContrast_flipBlock E₀⟩,
      fun Q hQ h => finiteResponse_transpose hQ h, fun L hL h => ?_⟩⟩
  have hL' : 0 < (centeredCube d (L : ℝ)).side := Nat.cast_pos.2 hL
  rw [sampleContrast, sampleContrast, (finiteResponse_transpose hL' h).2]
  exact P4.blockContrast_flipBlock _

end HDHC.Plane
