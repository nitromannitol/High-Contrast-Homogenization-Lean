module

public import HDHC.Proofs.Walk.FluxVariance.Records

/-!
# The mark of a record that is given

Helper for node AC18d(2). The same records serve `LongRecordProjection` and `MarkPairing`, so the
mark is built on a given record of the reversed walk. The text is that of `W8.exists_flux_records`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H5

open HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- For given records of the reversed walk: the product of the mass at the start with the mark is a
measurable function of the record, the path has the law of one lifetime, and the second moment of
the mark with the mass is that of the walk. -/
theorem exists_marks (hE : E.IsEnvironment s K U) {t : ℝ} (ht : 0 < t) (hd : 1 ≤ d)
    (a c : (Fin d → ℤ) → Vec d) {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    (hP : RecordsEnvWalk E.transpose t (max s.k 1) 1 ν P path) :
    ∃ mz : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ,
      (∀ y, Measurable (P y).recordMap) ∧
      (∀ y l, MeasurableSet ((fun w => (path y w).flatten) ⁻¹' {l})) ∧
      (∀ y, Measurable (mz y)) ∧
      (∀ y, ∀ᵐ x ∂E.law, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
        (E.transpose.walk t x).pathWeight y l) ∧
      (∀ y, ∀ᵐ q ∂ν.prod E.law, mz y ((P y).recordMap q) =
        E.mass q.2 y * E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten) ∧
      ∀ y, ∫⁻ q, ENNReal.ofReal (E.mass q.2 y *
            E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten ^ 2) ∂ν.prod E.law =
        ∫⁻ x, ENNReal.ofReal (E.mass x y) * (E.transpose.walk t x).lexpect y
          (fun l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2)) ∂E.law := by
  classical
  have hM := W8.isMeasurableEnv hE
  have := hE.isProbabilityMeasure
  have hE' := (EnvironmentTranspose.proof d n s S E K U hE).1
  have hRLP := fun y => RecordLocality.proof (Fin d → ℤ) Ξ (fun _ => S) (P y)
  have hPm : ∀ y, Measurable (P y).recordMap := fun y => (hRLP y).1
  have hne : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure E.law
  set a0 : S := (Classical.choice hne) 0 with ha0
  set r0 : ℕ := max s.k 1 with hr0
  set mz : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ := fun y w =>
    E.mass (recordArray a0 w) y *
      E.fluxMark U t a c (recordArray a0 w) y (path y w).flatten with hmz
  have hpm : ∀ y l, MeasurableSet ((fun w => (path y w).flatten) ⁻¹' {l}) := fun y l =>
    measurable_record_path (hP y) (fun l => l = []) |> fun _ => by
      have h1 : (fun w => (path y w).flatten) ⁻¹' {l} =
          ⋃ (L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) (_ : L.flatten = l),
            path y ⁻¹' {L} := by
        ext w
        simp
      rw [h1]
      exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ => (hP y).measurable_path L
  have hmzm : ∀ y, Measurable (mz y) := fun y => by
    refine ((hM.mass y).comp (measurable_recordArray a0)).mul ?_
    exact measurable_of_countable_cases (fun w => (path y w).flatten) (hpm y)
      (fun l w => E.fluxMark U t a c (recordArray a0 w) y l)
      (fun l => (measurable_fluxMark hE t a c y l).comp (measurable_recordArray a0))
  have hadm : ∀ᵐ x ∂E.law, (E.transpose.walk t x).IsAdmissible := by
    filter_upwards [ae_goodSample hE] with x hx
    have h := (GlobalNetwork.proof d n hd (fun z => (E.field x z).transpose)
      fun z => (hx.transposed.regular z).isNetwork).2.2.2.2.2.2 U (max s.c 1)
      E.rateBound t (E.weights x) (E.mass x) hx.transposed ht hx.mass.area_le
    exact h.1
  have hlaw : ∀ y, ∀ᵐ x ∂E.law, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
      (E.transpose.walk t x).pathWeight y l := fun y => by
    filter_upwards [hadm] with x hx l
    exact measure_path_fibre (hP y) (hPm y) x hx l
  have hmzeq : ∀ y, ∀ᵐ q ∂ν.prod E.law, mz y ((P y).recordMap q) =
      E.mass q.2 y * E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten := fun y => by
    have h1 : ∀ᵐ q ∂ν.prod E.law, IsReadRecord r0 y (P y) (path y) q :=
      ae_isReadRecord (hP y) (hPm y) (hRLP y).2.1 hadm
    filter_upwards [h1] with q hq
    have hmass : ∀ v ∈ WalkPath.positions y (path y ((P y).recordMap q)).flatten,
        E.mass (recordArray a0 ((P y).recordMap q)) v = E.mass q.2 v := fun v hv => by
      refine hE.mass_local _ _ v fun z hz => ?_
      have hzq : z ∈ queriedFinset ((P y).recordMap q) := by
        rw [hq.2]
        refine Finset.mem_biUnion.2 ⟨v, List.mem_toFinset.2 hv, ?_⟩
        exact latticeBox_subset_latticeBox (k := s.k) (k' := r0) (m := 0)
          (self_mem_latticeBox 0 v.1) (by simp [hr0]) hz
      exact recordArray_eq a0 _ q.2 ((hRLP y).2.2.2.1 q.1 q.2) (mem_queriedFinset.1 hzq)
    have hy : y ∈ WalkPath.positions y (path y ((P y).recordMap q)).flatten := by
      simp [WalkPath.positions]
    have hmark : E.fluxMark U t a c (recordArray a0 ((P y).recordMap q)) y
          (path y ((P y).recordMap q)).flatten =
        E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten := by
      change WalkPath.jumpSum (slopeData a) y _ + (2 * E.rateBound + 1 / t)⁻¹ *
          WalkPath.occupation
            (fun v => currentData U c v / E.mass (recordArray a0 ((P y).recordMap q)) v) y _ =
        WalkPath.jumpSum (slopeData a) y _ + (2 * E.rateBound + 1 / t)⁻¹ *
          WalkPath.occupation (fun v => currentData U c v / E.mass q.2 v) y _
      unfold WalkPath.occupation
      congr 3
      exact List.map_congr_left fun v hv => by rw [hmass v hv]
    rw [hmz]
    simp only []
    rw [hmass y hy, hmark]
  refine ⟨mz, hPm, hpm, hmzm, hlaw, hmzeq, fun y => ?_⟩
  set F : Ξ × Sample d S → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (mz y ((P y).recordMap q) *
      E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten) with hF
  have hZm : Measurable fun q : Ξ × Sample d S =>
      E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten :=
    measurable_of_countable_cases (fun q => (path y ((P y).recordMap q)).flatten)
      (fun l => hPm y (hpm y l)) (fun l q => E.fluxMark U t a c q.2 y l)
      (fun l => (measurable_fluxMark hE t a c y l).comp measurable_snd)
  have hFm : Measurable F := (((hmzm y).comp (hPm y)).mul hZm).ennreal_ofReal
  have h1 : ∫⁻ q, ENNReal.ofReal (E.mass q.2 y *
        E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten ^ 2) ∂ν.prod E.law =
      ∫⁻ q, F q ∂ν.prod E.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [hmzeq y] with q hq
    rw [hF]
    simp only [hq]
    rw [mul_assoc, sq]
  rw [h1, lintegral_prod_symm _ hFm.aemeasurable]
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ x ∂E.law, ∀ᵐ ξ ∂ν, F (ξ, x) = ENNReal.ofReal (E.mass x y) *
      ENNReal.ofReal (E.fluxMark U t a c x y (path y ((P y).recordMap (ξ, x))).flatten ^ 2) := by
    have h3 := (Measure.measurePreserving_swap (μ := E.law) (ν := ν)).quasiMeasurePreserving.ae
      (hmzeq y)
    have h4 := Measure.ae_ae_of_ae_prod h3
    filter_upwards [h4, ae_goodSample hE] with x hx hg
    filter_upwards [hx] with ξ hξ
    change mz y ((P y).recordMap (ξ, x)) = _ at hξ
    rw [hF]
    simp only [hξ]
    rw [← ENNReal.ofReal_mul (hg.mass_nonneg y), mul_assoc, sq]
    rfl
  filter_upwards [h2, hadm] with x hx hax
  rw [lintegral_congr_ae hx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_record_lexpect (hP y) (hPm y) x hax
    fun l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2)

end HDHC.H5
