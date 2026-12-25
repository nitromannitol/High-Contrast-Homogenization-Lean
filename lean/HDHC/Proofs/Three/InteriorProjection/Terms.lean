module

public import HDHC.Proofs.Three.InteriorProjection.Compare
public import HDHC.Proofs.Three.UnitTestSize.Moments

/-!
# The terms of the pairing with the records of the walks

Helpers for `InteriorProjection.Stmt`: a weight that the record determines can be moved inside the
projection, the exceptional parts follow from this, and the procedure of a cell reaches a box only
if the walk from its start reaches it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H7

/-- The Cauchy-Schwarz inequality for a sum of integrals with weights. -/
theorem sq_tsum_lintegral_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (w f g : ι → Ω → ℝ≥0∞) (hw : ∀ i, AEMeasurable (w i) μ) (hf : ∀ i, AEMeasurable (f i) μ)
    (hg : ∀ i, AEMeasurable (g i) μ) :
    (∑' i, ∫⁻ x, w i x * (f i x * g i x) ∂μ) ^ 2 ≤
      (∑' i, ∫⁻ x, w i x * f i x ^ 2 ∂μ) * ∑' i, ∫⁻ x, w i x * g i x ^ 2 ∂μ := by
  have h2 : ∀ u : ℝ≥0∞, (u ^ (1 / 2 : ℝ)) ^ 2 = u := fun u => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have h1 : ∀ i, ∫⁻ x, w i x * (f i x * g i x) ∂μ ≤
      (∫⁻ x, w i x * f i x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, w i x * g i x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro i
    have h3 := W8.lintegral_mul_sq_le (μ := μ) (f := fun x => w i x ^ (1 / 2 : ℝ) * f i x)
      (g := fun x => w i x ^ (1 / 2 : ℝ) * g i x) (((hw i).pow_const _).mul (hf i))
      (((hw i).pow_const _).mul (hg i))
    have h4 : ∀ x, w i x ^ (1 / 2 : ℝ) * f i x * (w i x ^ (1 / 2 : ℝ) * g i x) =
        w i x * (f i x * g i x) := fun x => by
      rw [mul_mul_mul_comm, ← sq, h2]
    simp only [h4, mul_pow, h2] at h3
    have h5 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h5
  refine (pow_le_pow_left' (ENNReal.tsum_le_tsum h1) 2).trans ?_
  have h6 := W8.tsum_mul_sq_le (fun _ : ι => (1 : ℝ≥0∞))
    (fun i => (∫⁻ x, w i x * f i x ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    (fun i => (∫⁻ x, w i x * g i x ^ 2 ∂μ) ^ (1 / 2 : ℝ))
  simp only [one_mul, h2] at h6
  exact h6

/-- A weight that is measurable for the σ-algebra can be moved inside the conditional
expectation. -/
theorem lintegral_mul_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {h : Ω → ℝ} (hh : Integrable h μ) (h0 : ∀ x, 0 ≤ h x)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ x, f x * ENNReal.ofReal ((μ[h | m]) x) ∂μ = ∫⁻ x, f x * ENNReal.ofReal (h x) ∂μ := by
  have hc0 : 0 ≤ᵐ[μ] μ[h | m] := condExp_nonneg (Filter.Eventually.of_forall h0)
  have hgm : AEMeasurable (fun x => ENNReal.ofReal ((μ[h | m]) x)) μ :=
    (stronglyMeasurable_condExp.mono hm).measurable.ennreal_ofReal.aemeasurable
  have hhm : AEMeasurable (fun x => ENNReal.ofReal (h x)) μ :=
    hh.aemeasurable.ennreal_ofReal
  have hfm : AEMeasurable f μ := (hf.mono hm le_rfl).aemeasurable
  have h1 : (μ.withDensity fun x => ENNReal.ofReal ((μ[h | m]) x)).trim hm =
      (μ.withDensity fun x => ENNReal.ofReal (h x)).trim hm := by
    refine @Measure.ext _ m _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA,
      withDensity_apply _ (hm _ hA), withDensity_apply _ (hm _ hA),
      ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae hc0),
      ← ofReal_integral_eq_lintegral_ofReal hh.integrableOn
        (ae_restrict_of_ae (Filter.Eventually.of_forall h0)),
      setIntegral_condExp hm hh hA]
  have h2 := congrArg (fun ρ : @Measure Ω m => ∫⁻ x, f x ∂ρ) h1
  simp only [lintegral_trim hm hf] at h2
  rw [lintegral_withDensity_eq_lintegral_mul₀ hgm hfm,
    lintegral_withDensity_eq_lintegral_mul₀ hhm hfm] at h2
  simpa only [Pi.mul_apply, mul_comm] using h2

/-- The even powers of a conditional expectation under a weight of the σ-algebra. -/
theorem lintegral_mul_condExp_pow {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {G : Ω → ℝ} (hG : Integrable G μ) {k : ℕ}
    (hGk : Integrable (fun x => G x ^ (2 * k)) μ) {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ x, f x * ENNReal.ofReal ((μ[G | m]) x ^ (2 * k)) ∂μ ≤
      ∫⁻ x, f x * ENNReal.ofReal (G x ^ (2 * k)) ∂μ := by
  have heven : Even (2 * k) := even_two_mul k
  have h1 : ∀ᵐ x ∂μ, (μ[G | m]) x ^ (2 * k) ≤ (μ[fun x => G x ^ (2 * k) | m]) x :=
    ConvexOn.map_condExp_le_univ (φ := fun u : ℝ => u ^ (2 * k)) hm heven.convexOn_pow
      (continuous_pow _).lowerSemicontinuous hG hGk
  refine (lintegral_mono_ae (h1.mono fun x hx =>
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hx))).trans_eq ?_
  exact lintegral_mul_condExp hm hGk (fun x => heven.pow_nonneg _) hf

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- A weight `m_y Φ(path)` is determined by the record of the walk from `y`. -/
theorem exists_record_weight (hE : E.IsEnvironment s K U) (t : ℝ) {Ξ : Type} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)} {y : Contact d n}
    (hR : RecordsWalk ν (E.walk t) (fun v => latticeBox (max s.k 1) v.1) (Pi.single 1 1) y P
      path)
    (hadm : ∀ᵐ X ∂E.law, (E.walk t X).IsAdmissible) (Φ : WPath d n → ℝ≥0∞) :
    ∃ f : Ξ × Sample d S → ℝ≥0∞,
      Measurable[MeasurableSpace.comap P.recordMap inferInstance] f ∧
        (fun p => ENNReal.ofReal (E.mass p.2 y) * Φ (path (P.recordMap p)).flatten)
          =ᵐ[ν.prod E.law] f := by
  classical
  have := hE.isProbabilityMeasure
  have hRL := RecordLocality.proof (Fin d → ℤ) Ξ (fun _ => S) P
  have hne : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure E.law
  set a0 : S := (Classical.choice hne) 0 with ha0
  set g : Record Ξ (fun _ : Fin d → ℤ => S) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (E.mass (W8.recordArray a0 w) y) * Φ (path w).flatten with hg
  have hpm : ∀ l, MeasurableSet ((fun w => (path w).flatten) ⁻¹' {l}) := fun l => by
    have h1 : (fun w => (path w).flatten) ⁻¹' {l} =
        ⋃ (L : List (WPath d n)) (_ : L.flatten = l), path ⁻¹' {L} := by
      ext w
      simp
    rw [h1]
    exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ => hR.measurable_path L
  have hgm : Measurable g := by
    refine ((hE.measurable_mass y).comp (W8.measurable_recordArray a0)).ennreal_ofReal.mul ?_
    exact W8.measurable_of_countable_cases (fun w => (path w).flatten) hpm
      (fun l _ => Φ l) fun _ => measurable_const
  refine ⟨fun p => g (P.recordMap p), hgm.comp (comap_measurable _), ?_⟩
  have hstop : P.StopsAE ν E.law :=
    stopsAE_of_ae _ (hadm.mono fun X hX => (hR.queried X hX).mono fun _ h => h.1)
  have hbox : ∀ᵐ p ∂ν.prod E.law, ∀ i ∈ latticeBox s.k y.1, i ∈ (P.recordMap p).queried := by
    have h1 : MeasurableSet {p : Ξ × Sample d S |
        ∀ i ∈ latticeBox s.k y.1, i ∈ (P.recordMap p).queried} := by
      have h2 : {p : Ξ × Sample d S | ∀ i ∈ latticeBox s.k y.1, i ∈ (P.recordMap p).queried} =
          ⋂ i ∈ latticeBox s.k y.1, P.recordMap ⁻¹' {w | i ∈ w.queried} := by
        ext p
        simp
      rw [h2]
      exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        hRL.1 (RecordW1.measurableSet_mem_queried i)
    refine ae_prod_of_ae_ae h1 (hadm.mono fun X hX => ?_)
    filter_upwards [(hR.queried X hX)] with ξ hξ i hi
    change i ∈ (P.record ξ X).queried
    rw [hξ.2]
    refine Set.mem_iUnion₂.2 ⟨y, self_mem_positions _ _, ?_⟩
    exact Finset.mem_coe.2 (W8.latticeBox_subset_latticeBox (m := 0)
      (W8.self_mem_latticeBox 0 y.1) (by simp) hi)
  filter_upwards [hbox] with p hp
  have h1 : E.mass (W8.recordArray a0 (P.recordMap p)) y = E.mass p.2 y :=
    hE.mass_local _ _ y fun i hi =>
      W8.recordArray_eq a0 (P.recordMap p) p.2 (hRL.2.2.2.1 p.1 p.2) (hp i hi)
  simp only [hg, h1]

end HDHC.H7
