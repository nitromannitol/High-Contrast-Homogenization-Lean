module

public import HDHC.Defs.Walk.Recording
public import HDHC.Defs.Walk.Stopping
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The walk as an adaptive procedure, with a random start and a stopping set

Node D6.5 in the form needed by AC19a and E46.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- `WalkRecord` with a random start and a set `D z` of allowed positions. First an index `z` is
chosen with the deterministic probabilities `α z`, in the uses a face `P_z`. Then the array is
read in the finite set `init z`, and the start `x` is chosen with the probabilities `σ z X x`,
which depend on the array only through `init z`, in the uses `m_x / m(P_z)`. From `x` the walk is
recorded as in `WalkRecord`, but the procedure stops at the first position outside `D z`. This
position is the last one of the recorded path, so the record shows that the walk has left `D z`
(`WalkPath.endpoint_exitCut_notMem_iff`). The law of index, start and path is the image of the law
without stopping under the map `exitCutTrips`. The array is read near the positions in `D z` only,
not near the exit position; so all queries are in `init z ∪ ⋃_{y ∈ D z} nbhd y`, a finite set if
`D z` is finite. For `D z = univ` nothing is stopped. -/
def WalkRecordStart.Stmt : Prop :=
  ∀ (ι V I Z : Type) [Countable ι] [Countable V] [Countable I] [Countable Z] (S : I → Type)
    [∀ i, MeasurableSpace (S i)] (W : (∀ i, S i) → KilledWalk ι V) (nbhd : V → Finset I)
    (κ t : ℝ),
    (∀ X, (W X).clock = κ ∧ (W X).time = t) →
    (∀ c x y, Measurable fun X => (W X).net.rate c x y) → (∀ x, Measurable fun X => (W X).mass x) →
    (∀ (x : V) (X X' : ∀ i, S i), (∀ i ∈ nbhd x, X i = X' i) →
      (W X).mass x = (W X').mass x ∧ ∀ c y, (W X).net.rate c x y = (W X').net.rate c x y) →
    ∀ (ρ : ℕ → ℝ≥0∞) (α : Z → ℝ≥0∞) (init : Z → Finset I) (σ : Z → (∀ i, S i) → V → ℝ≥0∞)
      (D : Z → Set V),
    ∑' q, ρ q = 1 → ∑' z, α z = 1 → (∀ z x, Measurable fun X => σ z X x) →
    (∀ z X, (W X).IsAdmissible → ∑' x, σ z X x = 1) →
    (∀ z X X', (∀ i ∈ init z, X i = X' i) → σ z X = σ z X') →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (_ : StandardBorelSpace Ξ) (ν : Measure Ξ)
      (P : Procedure Ξ S) (start : Record Ξ S → Option (Z × V))
      (path : Record Ξ S → List (List (WalkStep ι V))),
      IsProbabilityMeasure ν ∧ (∀ s, MeasurableSet (start ⁻¹' {s})) ∧
      (∀ L, MeasurableSet (path ⁻¹' {L})) ∧
      (∀ X, (W X).IsAdmissible → ∀ z x L,
        ν {ξ | start (P.record ξ X) = some (z, x) ∧ path (P.record ξ X) = L} =
          α z * σ z X x * ∑' L' : {L' // WalkPath.exitCutTrips (D z) x L' = L},
            ρ L'.1.length * (W X).lifetimesWeight L'.1.length x L'.1) ∧
      ∀ X, (W X).IsAdmissible → ∀ᵐ ξ ∂ν, P.Stops ξ X ∧
        ∃ z x, start (P.record ξ X) = some (z, x) ∧ (P.record ξ X).queried =
          (init z : Set I) ∪
            ⋃ y ∈ {y | y ∈ WalkPath.positions x (path (P.record ξ X)).flatten ∧ y ∈ D z},
              (nbhd y : Set I)

end HDHC
