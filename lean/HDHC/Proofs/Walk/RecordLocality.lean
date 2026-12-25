module

public import HDHC.Statements.Walk.RecordLocality
public import HDHC.Proofs.Walk.RecordLocality.Sequences

/-!
# Proof of `RecordLocality`
-/

public section

open MeasureTheory

namespace HDHC

theorem RecordLocality.proof : RecordLocality.Stmt := by
  intro I Ξ _ _ S _ P
  have hrec := RecordW1.measurable_recordMap P
  have hstop := RecordW1.measurableSet_stops P
  refine ⟨hrec, hstop, fun ξ x x' h hx => RecordW1.stops_and_record_eq_of_eqOn h hx,
    RecordW1.record_data P, fun s _ => ?_⟩
  classical
  by_cases hne : Nonempty (∀ i, S i)
  swap
  · refine ⟨∅, fun q => (q.1, ⟨0, Fin.elim0⟩), MeasurableSet.empty,
      measurable_fst.prodMk measurable_const, fun ξ x => (hne ⟨x⟩).elim⟩
  obtain ⟨x₀⟩ := hne
  -- extend values on `s` by a fixed array
  let ext : (∀ i : s, S i) → ∀ i, S i := fun y i => if h : i ∈ s then y ⟨i, h⟩ else x₀ i
  have hext : Measurable ext := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ s
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply _
    · simp only [ext, h, dite_false]
      exact measurable_const
  have hE : Measurable fun q : Ξ × ∀ i : s, S i => (q.1, ext q.2) :=
    measurable_fst.prodMk (hext.comp measurable_snd)
  have hagree : ∀ (x : ∀ i, S i), ∀ i ∈ s, x i = ext (restrictTo s x) i := fun x i hi => by
    simp [ext, hi, restrictTo]
  refine ⟨{q | P.Stops q.1 (ext q.2) ∧ (P.record q.1 (ext q.2)).queried = s},
    fun q => P.recordMap (q.1, ext q.2),
    (hE hstop).inter ((hrec.comp hE) (RecordW1.measurableSet_queried_eq s)),
    hrec.comp hE, fun ξ x => ?_⟩
  have key : P.Stops ξ (ext (restrictTo s x)) →
      (P.record ξ (ext (restrictTo s x))).queried = s →
      P.Stops ξ x ∧ P.record ξ x = P.record ξ (ext (restrictTo s x)) := fun h1 h2 =>
    RecordW1.stops_and_record_eq_of_eqOn h1 fun i hi => (hagree x i (h2 ▸ hi)).symm
  refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩, fun ⟨h1, h2⟩ => (key h1 h2).2⟩
  · have := RecordW1.stops_and_record_eq_of_eqOn h1 fun i hi => hagree x i (h2 ▸ hi)
    exact ⟨this.1, (congrArg Record.queried this.2).trans h2⟩
  · exact ⟨(key h1 h2).1, (congrArg Record.queried (key h1 h2).2).trans h2⟩

end HDHC
