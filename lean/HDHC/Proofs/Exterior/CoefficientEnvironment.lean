module

public import HDHC.Statements.Exterior.CoefficientEnvironment
public import HDHC.Defs.Walk.SanityRecord
public import HDHC.Proofs.Cube.NormalizedCell
public import HDHC.Proofs.Cell.RobinMeasurable

/-!
# The environment of a law of coefficient fields

Target `CoefficientEnvironment.Stmt`.
-/

public section

open MeasureTheory Matrix

namespace HDHC.X10

/-- Translating a normalized field twice is translating it by the sum. -/
theorem translate_translate {d : ℕ} (z b : Fin d → ℤ) (a : CoeffSpace d) :
    translateCoeff z (translateCoeff b a) = translateCoeff (z + b) a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have h1 := translateField_ae z (translateCoeff b a).1
  have h2 := (measurePreserving_add_right (volume : Measure (Vec d))
    (intVec z)).quasiMeasurePreserving.tendsto_ae (translateField_ae b a.1)
  have h3 := translateField_ae (z + b) a.1
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  change translateField z (translateField b a.1) x = translateField (z + b) a.1 x
  refine h1.trans (h2.trans ?_)
  rw [h3]
  congr 1
  funext i
  simp [intVec, add_assoc]

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `CoefficientEnvironment.Stmt`. -/
theorem CoefficientEnvironment.proof : CoefficientEnvironment.Stmt := by
  intro d γ hd hγ hγ1
  have : NeZero d := ⟨by omega⟩
  choose! C₀ hC using fun (m : ℝ) (hm : 0 < m) => lintegral_normalizedWeight_le hγ hγ1 hm
  refine ⟨C₀, fun K P E₀ Ψ Sc hK hP H₀ hH₀ ht => ?_⟩
  set Q := normalizedLaw P E₀ H₀ hH₀ ht with hQ
  let N := normalizedWeight E₀ γ H₀ hH₀ ht
  have hNm : Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] N :=
    measurable_normalizedWeight
  have hae := ae_normalizedWeight_bound (hH₀ := hH₀) (ht := ht) hP
  have hPp := hP.isProbabilityMeasure
  have hres := (RescaledLaw.proof d _ ht H₀ hH₀.1)
  have hrm : Measurable (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1) := hres.1 Set.univ
  have hQp : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).2 hPp
  have hQs : IsStationaryLaw Q := (hres.2.2 P hPp).1 hP.stationary
  have hQr : IsUnitRangeLaw Q := (hres.2.2 P hPp).2.1 hP.unitRange
  refine ⟨fun a => max 1 (N a).toReal, ?_, fun a => le_max_left _ _, ?_, ?_⟩
  · exact Measurable.max measurable_const (ENNReal.measurable_toReal.comp hNm)
  · filter_upwards [hae] with a ha z
    rw [max_eq_right (ha z).2.1]
    exact (ha z).2.2.1
  · intro S _ data weight hdata hweight hdw κ
    have hX : ∀ z, Measurable[coeffSigma d (unitCell z).toSet]
        fun a => data (translateCoeff z a) := fun z =>
      hdata.comp (C3.measurable_translateCoeff_cell z)
    have hXm : Measurable fun a (z : Fin d → ℤ) => data (translateCoeff z a) :=
      Measurable.of_eval fun z => (hX z).mono (coeffSigma_mono (Set.subset_univ _)) le_rfl
    refine ⟨(Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 hQp, fun b => ?_,
      isRangeDependent_of_isUnitRangeLaw hQr (S := fun _ => S) _ hX, hweight, ?_, fun a ha => ?_⟩
    · have hs : Measurable (shiftSample (S := S) b) :=
        Measurable.of_eval fun z => measurable_pi_apply _
      rw [Measure.map_map hs hXm]
      conv_rhs => rw [← hQs b, Measure.map_map hXm (measurable_translateCoeff b)]
      congr 1
      funext a z
      simp [shiftSample, translate_translate]
    · rw [ae_all_iff]
      intro z
      have hms : MeasurableSet {x : (Fin d → ℤ) → S | 1 ≤ weight (x z)} :=
        measurableSet_le measurable_const (hweight.comp (measurable_pi_apply z))
      refine (ae_map_iff hXm.aemeasurable hms).2 ?_
      exact Filter.Eventually.of_forall fun a => by rw [hdw]; exact le_max_left _ _
    · refine (lintegral_map (f := fun x : (Fin d → ℤ) → S => ENNReal.ofReal (weight (x 0)) ^ a)
        (((hweight.comp (measurable_pi_apply _)).ennreal_ofReal).pow_const a) hXm).trans_le ?_
      refine le_trans (lintegral_mono_ae ?_)
        (hC a (by linarith) K hK d P E₀ Ψ Sc hP H₀ hH₀ ht 0)
      filter_upwards [hae] with x hx
      rw [hdw]
      change ENNReal.ofReal
          (max 1 (normalizedWeight E₀ γ H₀ hH₀ ht (translateCoeff 0 x)).toReal) ^ a ≤ _
      rw [max_eq_right (hx 0).2.1, ENNReal.ofReal_toReal (hx 0).1.ne]
end HDHC
