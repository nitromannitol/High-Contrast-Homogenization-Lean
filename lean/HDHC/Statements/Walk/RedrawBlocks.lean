module

public import HDHC.Defs.Walk.Record
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The redraw of one of several independent arrays

Node R2-blocks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- The indices are divided into blocks by a function `b`. The blocks are independent and each one
is range dependent. A procedure may query all blocks. The block `j` can be redrawn: the second array
agrees with the first one off the block and at the indices of the block that are not near a query in
the block, and its part on the block has its original law and is independent of the record **and**
of all other blocks. The last two clauses say this for the generated σ-fields, and as a formula for
the joint law. Data that are given for free are part of the seed. -/
def RedrawBlocks.Stmt : Prop :=
  ∀ (I J Ξ : Type) [Countable I] [Countable J] [MeasurableSpace Ξ] (S : I → Type)
    [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)] (b : I → J)
    (near : I → I → Prop) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q],
    iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q →
    (∀ (j : J) (A B : Set I), A ⊆ b ⁻¹' {j} → B ⊆ b ⁻¹' {j} → (∀ i ∈ A, ∀ i' ∈ B, ¬ near i i') →
      IndepFun (restrictTo (S := S) A) (restrictTo (S := S) B) Q) →
    ∀ P : Procedure Ξ S, P.StopsAE ν Q → ∀ j : J,
      ∃ κ : Kernel (Ξ × ∀ i, S i) (∀ i, S i), IsMarkovKernel κ ∧
        (∀ p, ∀ᵐ x' ∂κ p, ∀ i,
          (b i = j → ∀ i' ∈ (P.recordMap p).queried, b i' = j → ¬ near i i') → x' i = p.2 i) ∧
        Indep
          (MeasurableSpace.comap
            (fun r => (P.recordMap r.1, restrictTo (b ⁻¹' {j})ᶜ r.1.2)) inferInstance)
          (MeasurableSpace.comap (fun r => restrictTo (b ⁻¹' {j}) r.2) inferInstance)
          ((ν.prod Q) ⊗ₘ κ) ∧
        (((ν.prod Q) ⊗ₘ κ).map fun r =>
            ((P.recordMap r.1, restrictTo (b ⁻¹' {j})ᶜ r.1.2), restrictTo (b ⁻¹' {j}) r.2)) =
          ((ν.prod Q).map fun p => (P.recordMap p, restrictTo (b ⁻¹' {j})ᶜ p.2)).prod
            (Q.map (restrictTo (b ⁻¹' {j})))

end HDHC
