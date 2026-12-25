module

public import HDHC.Defs.Walk.Record
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Simulation of a record from separated blocks

Used only for `d = 3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- `(B j)` are pairwise disjoint and pairwise not near, and only finitely many of them are near a
given index. A procedure on the range dependent array `x` can be simulated by a procedure that
queries whole blocks `y j = (x i)_{i ∈ B j}`, with a seed of its own that is independent of the
array: the simulated record, together with all blocks, has the same law as the original record with
all blocks. Every block that is read is near an index in the simulated query set, and no block is
read twice. -/
def RecordSimulation.Stmt : Prop :=
  ∀ (I J Ξ : Type) [Countable I] [Countable J] [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    (S : I → Type) [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
    (near : I → I → Prop) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q],
    Std.Symm near → IsRangeDependent near Q →
    ∀ B : J → Set I, (∀ j j', j ≠ j' → Disjoint (B j) (B j') ∧
      ∀ i ∈ B j, ∀ i' ∈ B j', ¬ near i i') →
      (∀ i, {j | ∃ i' ∈ B j, near i' i}.Finite) →
      ∀ P : Procedure Ξ S, P.StopsAE ν Q →
        ∃ (Ξ' : Type) (_ : MeasurableSpace Ξ') (_ : StandardBorelSpace Ξ') (ν' : Measure Ξ')
          (_ : IsProbabilityMeasure ν') (P' : Procedure Ξ' fun j => ∀ i : B j, S i)
          (g : Record Ξ' (fun j => ∀ i : B j, S i) → Record Ξ S),
          let Y : (∀ i, S i) → ∀ j, ∀ i : B j, S i := fun x j => restrictTo (B j) x
          Measurable g ∧ P'.StopsAE ν' (Q.map Y) ∧
          ((ν'.prod (Q.map Y)).map fun p => (p.2, g (P'.recordMap p))) =
            ((ν.prod Q).map fun p => (Y p.2, P.recordMap p)) ∧
          (∀ᵐ p ∂ν'.prod (Q.map Y), ∀ j ∈ (P'.recordMap p).queried,
            ∃ i ∈ B j, ∃ i' ∈ (g (P'.recordMap p)).queried, near i i') ∧
          ∀ᵐ p ∂ν'.prod (Q.map Y), Function.Injective fun k => ((P'.recordMap p).2.2 k).1

end HDHC
