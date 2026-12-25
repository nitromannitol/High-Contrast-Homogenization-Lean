module

public import HDHC.Proofs.Three.LongRecord.Records
public import HDHC.Proofs.Three.Tests
public import HDHC.Proofs.Walk.WalkTrips
public import HDHC.Proofs.Walk.MassVariance.Records

/-!
# Records of the walk with trips as records of one long lifetime

Helpers for nodes AC18d. A procedure that records a geometric number of lifetimes of mean `t₀`
records, after the trips are joined, one lifetime of mean `t` (`WalkTrips`). So the same procedures
serve `LongRecordProjection`, which asks for the trips, and the statements of the walk about one
lifetime.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- For every start a procedure that records the walk with trips; with the trips joined it records
one lifetime of the longer walk. -/
theorem exists_trip_records (hE : E.IsEnvironment s K U) {t₀ t : ℝ} (ht₀ : 1 ≤ t₀)
    (htt : t₀ ≤ t) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
      (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
        List (List (WalkStep (Fin d → ℤ) (Contact d n)))),
      (∀ y, RecordsWalk ν (E.walk t₀) (fun y' => latticeBox (max s.k 1) y'.1) (tripLaw (t₀ / t))
        y (P y) (path y)) ∧
      RecordsEnvWalk E t (max s.k 1) 1 ν P fun y w => [(path y w).flatten] := by
  classical
  have hM := W8.isMeasurableEnv hE
  have ht0 : 0 < t₀ := by linarith
  have ht : 0 < t := by linarith
  set r0 : ℕ := max s.k 1 with hr0
  have hloc : ∀ (y : Contact d n) (X X' : Sample d S), (∀ i ∈ latticeBox r0 y.1, X i = X' i) →
      (E.walk t₀ X).mass y = (E.walk t₀ X').mass y ∧
        ∀ c z, (E.walk t₀ X).net.rate c y z = (E.walk t₀ X').net.rate c y z := by
    intro y X X' h
    refine ⟨hE.mass_local X X' y fun z hz => h z (W8.latticeBox_subset_latticeBox (m := 0)
      (W8.self_mem_latticeBox 0 y.1) (by simp [hr0]) hz), fun c z => ?_⟩
    change (∑ i, ∑ j, if glue c i = y ∧ glue c j = z ∧ i ≠ j then
        (-E.field X c i j).toNNReal else 0) =
      ∑ i, ∑ j, if glue c i = y ∧ glue c j = z ∧ i ≠ j then
        (-E.field X' c i j).toNNReal else 0
    by_cases hc : c ∈ latticeBox r0 y.1
    · have h1 : E.field X c = E.field X' c := by simp only [WalkEnv.field, h c hc]
      rw [h1]
    · have h1 : ∀ i : Terminal d n, glue c i ≠ y := fun i hi => by
        refine hc (W8.mem_latticeBox.2 fun j => ?_)
        have h2 := W8.abs_glue_sub_le c i j
        rw [hi, abs_sub_comm] at h2
        exact h2.trans (by exact_mod_cast le_max_right s.k 1)
      simp [h1]
  obtain ⟨Ξ, mΞ, -, ν, hν, hrec⟩ := WalkRecord.proof (Fin d → ℤ) (Contact d n) (Fin d → ℤ)
    (fun _ => S) (fun x => E.walk t₀ x) (fun y => latticeBox r0 y.1) (2 * E.rateBound) t₀
    (fun _ => ⟨rfl, rfl⟩) (hM.rate t₀) hM.mass hloc
  have hex := fun y : Contact d n => hrec (tripLaw (t₀ / t)) y
    (tsum_tripLaw (div_pos ht0 ht) ((div_le_one ht).2 htt))
  choose P path hP using hex
  refine ⟨Ξ, mΞ, ν, hν, P, path, hP, fun y => ?_⟩
  have hPm : Measurable (P y).recordMap := (RecordLocality.proof _ Ξ _ (P y)).1
  have hadm : ∀ X, (E.walk t X).IsAdmissible → (E.walk t₀ X).IsAdmissible := fun X h =>
    ⟨h.regular, h.mass_pos, h.clock_pos, ht0, h.rate_le⟩
  refine ⟨fun L => ?_, fun X hX L => ?_, fun X hX => ?_⟩
  · have h1 : (fun w => [(path y w).flatten]) ⁻¹' {L} =
        ⋃ (L' : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) (_ : [L'.flatten] = L),
          path y ⁻¹' {L'} := by
      ext w
      simp
    rw [h1]
    exact MeasurableSet.iUnion fun L' => MeasurableSet.iUnion fun _ => (hP y).measurable_path L'
  · by_cases h : L.length = 1
    swap
    · have h0 : {ξ | [(path y ((P y).record ξ X)).flatten] = L} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ξ hξ => h ?_
        have h2 : [(path y ((P y).record ξ X)).flatten] = L := hξ
        rw [← h2]
        rfl
      rw [h0, measure_empty, Pi.single_eq_of_ne h, zero_mul]
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 h
    have hfm : MeasurableSet {ξ | (path y ((P y).record ξ X)).flatten = l} := by
      have h1 : {ξ | (path y ((P y).record ξ X)).flatten = l} =
          ⋃ (L' : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) (_ : L'.flatten = l),
            (fun ξ => (P y).recordMap (ξ, X)) ⁻¹' (path y ⁻¹' {L'}) := by
        ext ξ
        simp [Procedure.recordMap]
      rw [h1]
      exact MeasurableSet.iUnion fun L' => MeasurableSet.iUnion fun _ =>
        (hPm.comp measurable_prodMk_right) ((hP y).measurable_path L')
    have h1 := LongRecord.lintegral_path ν (E.walk t₀) t₀ t (E.walk t) (fun _ => rfl)
      (fun _ => rfl) _ y (P y) (path y) (hP y) X (hadm X hX)
      (hPm.comp measurable_prodMk_right)
      (fun L' => ({l} : Set _).indicator 1 L'.flatten)
    have h2 := (WalkTrips.proof (Fin d → ℤ) (Contact d n) (Fin d → ℤ) (E.walk t X) hX t₀ ht₀
      htt).1 y (({l} : Set _).indicator 1)
    have h3 : (fun ξ => ({l} : Set _).indicator
          (1 : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞)
          (path y ((P y).record ξ X)).flatten) =
        {ξ | (path y ((P y).record ξ X)).flatten = l}.indicator 1 := rfl
    rw [h2, h3, lintegral_indicator_one hfm, KilledWalk.lexpect,
      tsum_eq_single l fun l' hl' => by simp [hl']] at h1
    simp only [Set.indicator_of_mem (Set.mem_singleton l), Pi.one_apply, mul_one] at h1
    have h4 : {ξ | [(path y ((P y).record ξ X)).flatten] = [l]} =
        {ξ | (path y ((P y).record ξ X)).flatten = l} := by
      ext ξ
      simp
    rw [h4, h1]
    simp [KilledWalk.lifetimesWeight]
  · filter_upwards [(hP y).queried X (hadm X hX)] with ξ hξ
    refine ⟨hξ.1, ?_⟩
    simpa using hξ.2

end HDHC.H5
