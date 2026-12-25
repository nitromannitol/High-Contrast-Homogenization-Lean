module

public import HDHC.Defs.Walk.Recording
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The walk as an adaptive procedure
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- A walk whose rates and mass at `x` depend only on the array in the finite set `nbhd x`. There is
one law of the seed such that, for every start and every law `ρ` of the number of lifetimes, some
procedure records the walk in the sense of `RecordsWalk`. By `RecordLocality`, every measurable
function of the array on the query set, for instance `m_x`, is a function of the record too. A fixed
number of lifetimes is the case of a point mass `ρ`; the trips of (5.5)-trips are the case of a
geometric law. -/
def WalkRecord.Stmt : Prop :=
  ∀ (ι V I : Type) [Countable ι] [Countable V] [Countable I] (S : I → Type)
    [∀ i, MeasurableSpace (S i)] (W : (∀ i, S i) → KilledWalk ι V) (nbhd : V → Finset I)
    (κ t : ℝ),
    (∀ X, (W X).clock = κ ∧ (W X).time = t) →
    (∀ c x y, Measurable fun X => (W X).net.rate c x y) → (∀ x, Measurable fun X => (W X).mass x) →
    (∀ (x : V) (X X' : ∀ i, S i), (∀ i ∈ nbhd x, X i = X' i) →
      (W X).mass x = (W X').mass x ∧ ∀ c y, (W X).net.rate c x y = (W X').net.rate c x y) →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (_ : StandardBorelSpace Ξ) (ν : Measure Ξ),
      IsProbabilityMeasure ν ∧ ∀ (ρ : ℕ → ℝ≥0∞) (x : V), ∑' q, ρ q = 1 →
        ∃ (P : Procedure Ξ S) (path : Record Ξ S → List (List (WalkStep ι V))),
          RecordsWalk ν W nbhd ρ x P path

end HDHC
