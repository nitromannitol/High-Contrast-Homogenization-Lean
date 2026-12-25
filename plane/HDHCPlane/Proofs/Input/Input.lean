import HDHC.Proofs.Foundation.ReferenceContrastGeOne
import HDHCPlane.Proofs.Input.InputRescaling
import HDHCPlane.Proofs.Input.TheoremD
import HDHCPlane.Proofs.Input.TransposedLaw
import HDHCPlane.Statements.Input.Input

/-!
# Proposition `p:input`

Target `HDHC.Plane.Input.Stmt`, node S9. Theorem D is used for the law of `𝐚` and for the law of
`𝐚ᵀ`, the units are changed, and the two radii are replaced by their maximum and the two events by
their intersection, so that both are the same functions of the sample.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- `p:input` for one sample persists if the radius is increased. -/
theorem P4.isCorrector_mono {κ C X X' : ℝ} {abar : Mat 2} {φ : Potential} {a : CoeffSpace 2}
    (hκ : 0 < κ) (hC : 0 ≤ C) (h : IsCorrector κ C abar X φ a) (hX : X ≤ X') :
    IsCorrector κ C abar X' φ a := by
  have hX0 : 0 < X := one_pos.trans_le h.one_le
  refine ⟨h.one_le.trans hX, h.isH1Loc, h.equation, h.growth, fun r hr ψ η e => ?_,
    fun ϱ hϱ w hw => ?_⟩
  · refine (h.weak r (hX.trans hr) ψ η e).trans ?_
    have hr0 : 0 < r := hX0.trans_le (hX.trans hr)
    have : (X / r) ^ κ ≤ (X' / r) ^ κ := by gcongr
    have h1 : 0 ≤ intNorm (ellipse (shape (symmPart abar)) 0 r) ψ.toFun := Real.sqrt_nonneg _
    have h2 : 0 ≤ intNormVec (ellipse (shape (symmPart abar)) 0 r) ψ.grad := Real.sqrt_nonneg _
    have h3 : 0 ≤ vecLen η := Real.sqrt_nonneg _
    gcongr
  · obtain ⟨ξ, hξ⟩ := h.regularity ϱ (hX.trans hϱ) w hw
    exact ⟨ξ, fun r hr hr' => hξ r (hX.trans hr) hr'⟩

/-- The data of a law, with the radius and the event intersected with those of the law of `T 𝐚`,
where `T` commutes with the translations. -/
private theorem merge {κ C : ℝ} {m : ℕ} {M : ℝ≥0∞ → ℝ} {Pi : ℝ} (hκ : 0 < κ) (hC : 1 ≤ C)
    (hPi : 0 ≤ Pi) {P Q : Measure (CoeffSpace 2)} {T : CoeffSpace 2 → CoeffSpace 2}
    (hT : Measurable T) (hTt : ∀ n a, T (translateCoeff n a) = translateCoeff n (T a))
    (hQ : P.map T = Q) {S S' : CoeffSpace 2 → ℝ} {I J : InputData}
    (hI : IsInput κ C m M Pi P S I) (hJ : IsInput κ C m M Pi Q S' J) :
    IsInput κ C m (fun p => 2 * max (M p) 0) Pi P S
      { I with Ω := I.Ω ∩ T ⁻¹' J.Ω, X := fun a => max (I.X a) (J.X (T a)) } := by
  subst hQ
  refine ⟨hI.posDef, hI.measurableSet.inter (hT hJ.measurableSet), ?_, ?_,
    hI.measurable_X.max (hJ.measurable_X.comp hT),
    fun a => (hI.source_le a).trans (le_max_left _ _), ?_,
    fun a ha n i => hI.stationary a ha.1 n i, ?_⟩
  · filter_upwards [hI.ae_mem, ae_of_ae_map hT.aemeasurable hJ.ae_mem] with a h1 h2
    exact ⟨h1, h2⟩
  · intro n
    ext a
    have h1 := Set.ext_iff.1 (hI.invariant n) a
    have h2 := Set.ext_iff.1 (hJ.invariant n) (T a)
    simp only [Set.mem_preimage, Set.mem_inter_iff] at h1 h2 ⊢
    rw [hTt, h1, h2]
  · intro p hp hp'
    have h1 := hI.moment p hp hp'
    have h2 := hJ.moment p hp hp'
    rw [eLpNorm_map_measure hJ.measurable_X.aestronglyMeasurable hT.aemeasurable] at h2
    have h3 : eLpNorm (fun a => max (I.X a) (J.X (T a))) p P ≤
        eLpNorm I.X p P + eLpNorm (J.X ∘ T) p P := by
      have h4 : eLpNorm (fun a => max (I.X a) (J.X (T a))) p P ≤
          eLpNorm ((fun a => ‖I.X a‖) + fun a => ‖(J.X ∘ T) a‖) p P := by
        refine eLpNorm_mono_real
          (hI.measurable_X.max (hJ.measurable_X.comp hT)).aestronglyMeasurable fun a => ?_
        change ‖max (I.X a) (J.X (T a))‖ ≤ ‖I.X a‖ + ‖J.X (T a)‖
        simp only [Real.norm_eq_abs]
        exact (abs_max_le_max_abs_abs).trans
          (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      refine h4.trans ((eLpNorm_add_le hp).trans ?_)
      rw [eLpNorm_norm _ hI.measurable_X.aestronglyMeasurable,
        eLpNorm_norm _ (hJ.measurable_X.comp hT).aestronglyMeasurable]
    refine h3.trans ((add_le_add h1 h2).trans ?_)
    have h5 : ENNReal.ofReal (M p * Pi ^ m) ≤ ENNReal.ofReal (max (M p) 0 * Pi ^ m) :=
      ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
    refine (add_le_add h5 h5).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · intro a ha
    exact P4.isCorrector_mono hκ (zero_le_one.trans hC) (hI.isCorrector a ha.1)
      (le_max_left _ _)

/-- Transposition and the change of units commute, up to the sign of `H`. -/
theorem P4.transposeCoeff_rescaleCoeff {d : ℕ} (t : ℝ) (ht : 0 < t) (H : Mat d)
    (hH : IsSkewMat H) (hH' : IsSkewMat (-H)) (a : CoeffSpace d) :
    transposeCoeff (rescaleCoeff t ht H hH a) =
      rescaleCoeff t ht (-H) hH' (transposeCoeff a) := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [transposeCoeff_field (rescaleCoeff t ht H hH a),
    rescaleCoeff_field t ht H hH a, transposeCoeff_field a,
    rescaleCoeff_field t ht (-H) hH' (transposeCoeff a)] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [h2, h3, Matrix.transpose_smul, Matrix.transpose_sub, hH]

theorem Input.proof : Input.Stmt := by
  intro γ h0 h1
  obtain ⟨κ, C, m, hκ, hκ', hC, hD⟩ := TheoremD.proof γ h0 h1
  refine ⟨κ, C, m, hκ, hκ', hC, fun K hK => ?_⟩
  obtain ⟨M, hD⟩ := hD K hK
  refine ⟨fun p => 2 * max (M p) 0, fun P E₀ Ψ S h H₀ hH₀ ht Sn hSn => ?_⟩
  obtain ⟨hTm, hTt, hTr⟩ := TransposedLaw.proof 2
  have hP := h.isProbabilityMeasure
  obtain ⟨hTP, hTr2⟩ := (hTr P hP).1 E₀ γ K Ψ S h
  have hTmeas : Measurable (transposeCoeff (d := 2)) := hTm Set.univ
  have hskew : IsSkewMat (-H₀) := by
    have := hH₀.1
    unfold IsSkewMat at *
    rw [Matrix.transpose_neg, this]
  have hRm' : Measurable (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1) :=
    (RescaledLaw.proof 2 _ ht H₀ hH₀.1).1 Set.univ
  have hRm2 : Measurable (rescaleCoeff (balanceFactor E₀) ht (-H₀) hskew) :=
    (RescaledLaw.proof 2 _ ht (-H₀) hskew).1 Set.univ
  have hPi : 0 ≤ referenceContrast E₀ :=
    zero_le_one.trans (ReferenceContrastGeOne.proof 2 P E₀ γ K Ψ S hP h.coarse)
  obtain ⟨I0, hI0⟩ := hD P E₀ Ψ S h
  obtain ⟨J0, hJ0⟩ := hD (P.map transposeCoeff) (flipBlock E₀) Ψ (S ∘ transposeCoeff) hTP
  rw [hTr2] at hJ0
  obtain ⟨I1, -, -, -, -, hI1⟩ :=
    InputRescaling.proof κ C m M _ P S Sn I0 _ ht H₀ hH₀.1 hI0 hSn
  obtain ⟨J1, -, -, -, -, hJ1⟩ := InputRescaling.proof κ C m M _ (P.map transposeCoeff)
    (S ∘ transposeCoeff) (Sn ∘ transposeCoeff) J0 _ ht (-H₀) hskew hJ0 (fun a => by
      simp only [Function.comp]
      rw [P4.transposeCoeff_rescaleCoeff _ ht (-H₀) hskew (by simpa using hH₀.1)]
      simp only [neg_neg]
      exact hSn _)
  have hlaw : ((P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1)).map transposeCoeff) =
      (P.map transposeCoeff).map (rescaleCoeff (balanceFactor E₀) ht (-H₀) hskew) := by
    rw [Measure.map_map hTmeas hRm', Measure.map_map hRm2 hTmeas]
    congr 1
    funext a
    exact P4.transposeCoeff_rescaleCoeff _ ht H₀ hH₀.1 hskew a
  have hTT : transposeCoeff ∘ transposeCoeff (d := 2) = id := by
    funext a
    exact transposeCoeff_transposeCoeff a
  have hlaw2 : ((P.map transposeCoeff).map (rescaleCoeff (balanceFactor E₀) ht (-H₀) hskew)).map
      transposeCoeff = P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1) := by
    rw [← hlaw, Measure.map_map hTmeas hTmeas, hTT, Measure.map_id]
  refine ⟨_, ⟨J1.abar, J1.Ω ∩ (transposeCoeff ⁻¹' I1.Ω),
      fun a => max (J1.X a) (I1.X (transposeCoeff a)), J1.phi⟩,
    merge hκ hC hPi hTmeas hTt hlaw hI1 hJ1, ?_, fun a => ?_, fun a => ?_⟩
  · have := merge hκ hC hPi hTmeas hTt hlaw2 hJ1 hI1
    rw [hlaw]
    exact this
  · simp only [Set.mem_inter_iff, Set.mem_preimage, transposeCoeff_transposeCoeff, and_comm]
  · simp only [transposeCoeff_transposeCoeff, max_comm]

end HDHC.Plane
