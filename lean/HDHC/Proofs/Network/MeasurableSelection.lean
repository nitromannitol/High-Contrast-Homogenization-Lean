module

public import HDHC.Proofs.Network.MeasurableSelection.ClosedValued
public import HDHC.Statements.Network.MeasurableSelection
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Measurable choice from a closed relation

Target `MeasurableSelection.Stmt`.

The projection of the part of `F` over a closed ball of `ℝ^ι` is closed, because the ball is
compact. So the set of the `y` with a nonempty section is a countable union of closed sets. The map
`y ↦ {w | (y, w) ∈ F, ‖w‖ ≤ N(y)}`, where `N(y)` is the least radius with a nonempty set, has closed
values and satisfies the hypothesis of the selection lemma of `MeasurableSelection/ClosedValued`.
-/

@[expose] public section

open Metric Set

namespace HDHC

namespace SelectionN2

/-- The projection of a closed set of `Y × Z` over a compact set of `Z` is closed. -/
theorem isClosed_setOf_exists_mem {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Set (Y × Z)} (hF : IsClosed F) {C : Set Z} (hC : IsCompact C) :
    IsClosed {y | ∃ w ∈ C, (y, w) ∈ F} := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have h : IsClosed ((fun p : Y × C => (p.1, (p.2 : Z))) ⁻¹' F) :=
    hF.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext y
  simp

end SelectionN2

open SelectionN2 in
theorem MeasurableSelection.proof : MeasurableSelection.Stmt := by
  classical
  intro Y _ _ _ ι _ F hF
  set D : Set Y := {y | ∃ w, (y, w) ∈ F} with hDdef
  set E : ℕ → Set Y := fun N => {y | ∃ w ∈ closedBall (0 : ι → ℝ) N, (y, w) ∈ F} with hEdef
  have hE : ∀ N, MeasurableSet (E N) := fun N =>
    (isClosed_setOf_exists_mem hF (isCompact_closedBall _ _)).measurableSet
  have hDE : D = ⋃ N, E N := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨N, hN⟩ := exists_nat_ge ‖w‖
      exact ⟨N, w, mem_closedBall_zero_iff.2 hN, hw⟩
    · rintro ⟨_, w, _, hw⟩
      exact ⟨w, hw⟩
  have hD : MeasurableSet D := hDE ▸ MeasurableSet.iUnion hE
  refine ⟨hD, ?_⟩
  -- the least radius with a nonempty section, and `0` if there is none
  have htot : ∀ y, ∃ N : ℕ, y ∈ E N ∨ (y ∉ D ∧ N = 0) := by
    intro y
    by_cases hy : y ∈ D
    · rw [hDE, mem_iUnion] at hy
      exact hy.imp fun _ => Or.inl
    · exact ⟨0, Or.inr ⟨hy, rfl⟩⟩
  set R : Y → ℕ := fun y => Nat.find (htot y) with hR
  have hRm : Measurable R := measurable_find htot fun N =>
    (hE N).union (measurableSet_setOfPred.2
      ((measurableSet_setOfPred.1 hD).not.and measurable_const))
  have hRD : ∀ y ∈ D, y ∈ E (R y) := fun y hy =>
    (Nat.find_spec (htot y)).resolve_right fun h => h.1 hy
  set K : Y → Set (ι → ℝ) := fun y => {w | (y, w) ∈ F ∧ w ∈ closedBall (0 : ι → ℝ) (R y)} with hK
  have hKc : ∀ y, IsClosed (K y) := fun y =>
    (hF.preimage (Continuous.prodMk_right y)).inter isClosed_closedBall
  have hKm : ∀ C : Set (ι → ℝ), IsClosed C → MeasurableSet {y | (K y ∩ C).Nonempty} := by
    intro C hC
    have h : {y | (K y ∩ C).Nonempty} = ⋃ N : ℕ, R ⁻¹' {N} ∩
        {y | ∃ w ∈ C ∩ closedBall (0 : ι → ℝ) N, (y, w) ∈ F} := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hwF, hwb⟩, hwC⟩
        exact ⟨R y, rfl, w, ⟨hwC, hwb⟩, hwF⟩
      · rintro ⟨N, rfl, w, ⟨hwC, hwb⟩, hwF⟩
        exact ⟨w, ⟨hwF, hwb⟩, hwC⟩
    rw [h]
    exact MeasurableSet.iUnion fun N => (hRm (measurableSet_singleton N)).inter
      (isClosed_setOf_exists_mem hF
        ((isCompact_closedBall _ _).inter_left hC)).measurableSet
  obtain ⟨s, hsm, hs⟩ := exists_measurable_selector K hKc hKm
  refine ⟨s, hsm, fun y hy => (hs y ?_).1⟩
  obtain ⟨w, hwb, hwF⟩ := hRD y hy
  exact ⟨w, hwF, hwb⟩

end HDHC
