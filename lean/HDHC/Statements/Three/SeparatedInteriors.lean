module

public import HDHC.Defs.Three.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Records simulated from the interiors of a grid
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- AC7. The array is 2-dependent, and `Y j` is its part on the interior `B_j` of the grid of side
`l` with the phase `b`. Clause 1: the `Y j` are independent. Clause 2: for every procedure `P`
there is a procedure `P'` on the array `Y`, such that the projection of a function of `Y` on the
record of `P` is not larger than the one on the record of `P'`, and `ℙ(P' queries j | Y)` is at
most the conditional probability, given `Y`, that `P` queries a cell at distance at most one from
`B_j`. For a finite family with weights one sums over the procedures. Clause 2 follows from
`RecordSimulation`. -/
def SeparatedInteriors.Stmt : Prop :=
  ∀ (d l : ℕ) (b : Fin d → ℤ) (S Ξ : Type) [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Q : Measure ((Fin d → ℤ) → S)) [IsProbabilityMeasure Q], 1 ≤ d → 2 ≤ l →
    IsRangeDependent (latticeNear d 2) Q →
    let Y : ((Fin d → ℤ) → S) → ∀ j : Fin d → ℤ, gridInterior l b j → S :=
      fun x j => restrictTo (S := fun _ => S) (gridInterior l b j) x
    iIndepFun (fun j x => Y x j) Q ∧
    ∀ P : Procedure Ξ fun _ : Fin d → ℤ => S, P.StopsAE ν Q →
      ∃ (Ξ' : Type) (_ : MeasurableSpace Ξ') (_ : StandardBorelSpace Ξ') (ν' : Measure Ξ')
        (_ : IsProbabilityMeasure ν')
        (P' : Procedure Ξ' fun j : Fin d → ℤ => gridInterior l b j → S),
        P'.StopsAE ν' (Q.map Y) ∧
        (∀ G : (∀ j : Fin d → ℤ, gridInterior l b j → S) → ℝ, Measurable G →
          MemLp G 2 (Q.map Y) →
          ∫⁻ x, ENNReal.ofReal ((ν.prod Q)[fun x => G (Y x.2) |
              MeasurableSpace.comap P.recordMap inferInstance] x ^ 2) ∂ν.prod Q ≤
            ∫⁻ y, ENNReal.ofReal ((ν'.prod (Q.map Y))[fun y => G y.2 |
              MeasurableSpace.comap P'.recordMap inferInstance] y ^ 2) ∂ν'.prod (Q.map Y)) ∧
        ∀ j, ∀ᵐ x ∂Q, (ν' {ξ | j ∈ (P'.record ξ (Y x)).queried}).toReal ≤
          (Q[fun x => (ν {ξ | ∃ i ∈ gridInterior l b j, ∃ i' ∈ (P.record ξ x).queried,
              latticeNear d 2 i i'}).toReal | MeasurableSpace.comap Y inferInstance]) x

end HDHC
