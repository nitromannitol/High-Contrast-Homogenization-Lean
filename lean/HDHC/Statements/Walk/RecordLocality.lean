module

public import HDHC.Defs.Walk.Record

/-!
# Locality and measurability of the record
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- The record is a measurable function of the seed and the array. If the procedure stops, the
record does not change when the array is changed off the queried indices. For a finite set `s`, the
event that the procedure stops with the query set `s` is an event in the seed and the coordinates in
`s`, and on it the record is a measurable function of these. There are no exceptional null sets. -/
def RecordLocality.Stmt : Prop :=
  ∀ (I Ξ : Type) [Countable I] [MeasurableSpace Ξ] (S : I → Type) [∀ i, MeasurableSpace (S i)]
    (P : Procedure Ξ S),
    Measurable P.recordMap ∧
    MeasurableSet {p : Ξ × ∀ i, S i | P.Stops p.1 p.2} ∧
    (∀ (ξ : Ξ) (x x' : ∀ i, S i), P.Stops ξ x → (∀ i ∈ (P.record ξ x).queried, x i = x' i) →
      P.Stops ξ x' ∧ P.record ξ x' = P.record ξ x) ∧
    (∀ (ξ : Ξ) (x : ∀ i, S i), ∀ e ∈ Set.range (P.record ξ x).2.2, e.2 = x e.1) ∧
    ∀ s : Set I, s.Finite →
      ∃ (B : Set (Ξ × ∀ i : s, S i)) (g : (Ξ × ∀ i : s, S i) → Record Ξ S),
        MeasurableSet B ∧ Measurable g ∧ ∀ (ξ : Ξ) (x : ∀ i, S i),
          (P.Stops ξ x ∧ (P.record ξ x).queried = s ↔ (ξ, restrictTo s x) ∈ B) ∧
          ((ξ, restrictTo s x) ∈ B → P.record ξ x = g (ξ, restrictTo s x))

end HDHC
