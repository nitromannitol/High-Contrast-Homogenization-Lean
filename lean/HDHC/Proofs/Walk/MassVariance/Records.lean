module

public import HDHC.Proofs.Walk.WalkProjection.Samples
public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Proofs.Walk.MarkPairing.Path
public import HDHC.Proofs.Walk.AffineResolvent.Expect
public import HDHC.Proofs.Walk.WalkRecord

/-!
# Records of one lifetime of the walk in an environment

Helpers for nodes (6.4) and (6.6): `WalkRecord` applies to the walk of an environment, and the
recorded path has the law of one lifetime. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- For every start a procedure that records one lifetime of the walk. -/
theorem exists_env_records (hE : E.IsEnvironment s K U) (t : ℝ) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
      (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
        List (List (WalkStep (Fin d → ℤ) (Contact d n)))),
      RecordsEnvWalk E t (max s.k 1) 1 ν P path := by
  classical
  have hM := isMeasurableEnv hE
  set r0 : ℕ := max s.k 1 with hr0
  have hloc : ∀ (y : Contact d n) (X X' : Sample d S), (∀ i ∈ latticeBox r0 y.1, X i = X' i) →
      (E.walk t X).mass y = (E.walk t X').mass y ∧
        ∀ c z, (E.walk t X).net.rate c y z = (E.walk t X').net.rate c y z := by
    intro y X X' h
    refine ⟨hE.mass_local X X' y fun z hz => h z (latticeBox_subset_latticeBox (m := 0)
      (self_mem_latticeBox 0 y.1) (by simp [hr0]) hz), fun c z => ?_⟩
    change (∑ i, ∑ j, if glue c i = y ∧ glue c j = z ∧ i ≠ j then
        (-E.field X c i j).toNNReal else 0) =
      ∑ i, ∑ j, if glue c i = y ∧ glue c j = z ∧ i ≠ j then
        (-E.field X' c i j).toNNReal else 0
    by_cases hc : c ∈ latticeBox r0 y.1
    · have h1 : E.field X c = E.field X' c := by simp only [WalkEnv.field, h c hc]
      rw [h1]
    · have h1 : ∀ i : Terminal d n, glue c i ≠ y := fun i hi => by
        refine hc (mem_latticeBox.2 fun j => ?_)
        have h2 := abs_glue_sub_le c i j
        rw [hi, abs_sub_comm] at h2
        exact h2.trans (by exact_mod_cast le_max_right s.k 1)
      simp [h1]
  obtain ⟨Ξ, mΞ, -, ν, hν, hrec⟩ := WalkRecord.proof (Fin d → ℤ) (Contact d n) (Fin d → ℤ)
    (fun _ => S) (fun x => E.walk t x) (fun y => latticeBox r0 y.1) (2 * E.rateBound) t
    (fun _ => ⟨rfl, rfl⟩) (hM.rate t) hM.mass hloc
  have hex := fun y : Contact d n => hrec (Pi.single 1 1) y (tsum_pi_single 1 1)
  choose P path hP using hex
  exact ⟨Ξ, mΞ, ν, hν, P, path, hP⟩

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {P : Procedure Ξ fun _ : Fin d → ℤ => S}
  {path : Record Ξ (fun _ : Fin d → ℤ => S) → List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
  {W : Sample d S → KilledWalk (Fin d → ℤ) (Contact d n)} {r : ℕ} {y : Contact d n}

/-- The fibres of the recorded path, joined to one list. -/
theorem measurableSet_path_fibre
    (hrec : RecordsWalk ν W (fun v => latticeBox r v.1) (Pi.single 1 1) y P path)
    (hP : Measurable P.recordMap) (x : Sample d S)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    MeasurableSet ((fun ξ => (path (P.recordMap (ξ, x))).flatten) ⁻¹' {l}) := by
  have h1 : (fun ξ => (path (P.recordMap (ξ, x))).flatten) ⁻¹' {l} =
      ⋃ (L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) (_ : L.flatten = l),
        (fun ξ => P.recordMap (ξ, x)) ⁻¹' (path ⁻¹' {L}) := by
    ext ξ
    simp
  rw [h1]
  exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ =>
    (hP.comp measurable_prodMk_right) (hrec.measurable_path L)

theorem lintegral_record_lexpect
    (hrec : RecordsWalk ν W (fun v => latticeBox r v.1) (Pi.single 1 1) y P path)
    (hP : Measurable P.recordMap) (x : Sample d S) (hx : (W x).IsAdmissible)
    (Φ : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞) :
    ∫⁻ ξ, Φ (path (P.recordMap (ξ, x))).flatten ∂ν = (W x).lexpect y Φ := by
  refine (lintegral_path_record hrec x hx
    (fun L => (hP.comp measurable_prodMk_right) (hrec.measurable_path L)) Φ).trans ?_
  exact WalkW7.lexpectLifetimes_one _ _

theorem measure_path_fibre
    (hrec : RecordsWalk ν W (fun v => latticeBox r v.1) (Pi.single 1 1) y P path)
    (hP : Measurable P.recordMap) (x : Sample d S) (hx : (W x).IsAdmissible)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    ν ((fun ξ => (path (P.recordMap (ξ, x))).flatten) ⁻¹' {l}) = (W x).pathWeight y l := by
  classical
  have h1 := lintegral_record_lexpect hrec hP x hx (({l} : Set _).indicator 1)
  have h2 : (fun ξ => ({l} : Set _).indicator (1 : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞)
      (path (P.recordMap (ξ, x))).flatten) =
      ((fun ξ => (path (P.recordMap (ξ, x))).flatten) ⁻¹' {l}).indicator 1 := rfl
  rw [h2, lintegral_indicator_one (measurableSet_path_fibre hrec hP x l)] at h1
  rw [h1, KilledWalk.lexpect, tsum_eq_single l fun l' hl' => by simp [hl']]
  simp

/-- A function of the recorded path, joined to one list, is a measurable function of the
record. -/
theorem measurable_record_path
    (hrec : RecordsWalk ν W (fun v => latticeBox r v.1) (Pi.single 1 1) y P path)
    {β : Type*} [MeasurableSpace β] (Φ : List (WalkStep (Fin d → ℤ) (Contact d n)) → β) :
    Measurable fun w => Φ (path w).flatten := by
  let _ : MeasurableSpace (List (List (WalkStep (Fin d → ℤ) (Contact d n)))) := ⊤
  have h1 : Measurable path := measurable_to_countable' hrec.measurable_path
  exact (measurable_from_top (f := fun L => Φ L.flatten)).comp h1

end HDHC.W8
