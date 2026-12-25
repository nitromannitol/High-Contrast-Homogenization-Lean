module

public import HDHC.Defs.Walk.Chain
public import HDHC.Defs.Walk.Record

/-!
# Records of walks
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- The procedure `P` simulates the walk `W X` from `x`: the steps are a measurable function of the
record; for every array for which the walk is admissible they have the law of successive lifetimes,
their number `q` chosen with probability `ρ q` independently; and the query set is the union of the
sets `nbhd y` over the visited terminals `y`. -/
structure RecordsWalk {ι V I Ξ : Type*} [MeasurableSpace Ξ] {S : I → Type*}
    [∀ i, MeasurableSpace (S i)] (ν : Measure Ξ) (W : (∀ i, S i) → KilledWalk ι V)
    (nbhd : V → Finset I) (ρ : ℕ → ℝ≥0∞) (x : V) (P : Procedure Ξ S)
    (path : Record Ξ S → List (List (WalkStep ι V))) : Prop where
  measurable_path : ∀ L, MeasurableSet (path ⁻¹' {L})
  law : ∀ X, (W X).IsAdmissible → ∀ L, ν {ξ | path (P.record ξ X) = L} =
    ρ L.length * (W X).lifetimesWeight L.length x L
  queried : ∀ X, (W X).IsAdmissible → ∀ᵐ ξ ∂ν, P.Stops ξ X ∧ (P.record ξ X).queried =
    ⋃ y ∈ WalkPath.positions x (path (P.record ξ X)).flatten, (nbhd y : Set I)

end HDHC
