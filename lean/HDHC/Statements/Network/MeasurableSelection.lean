module

public import HDHC.Defs.Network.Class
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable choice from a closed relation
-/

@[expose] public section

namespace HDHC

/-- Let `F ⊆ Y × ℝ^ι` be closed. The set of the `y` with a nonempty section is Borel, and there is a
Borel map `s`, defined on all of `Y`, with `(y, s(y)) ∈ F` for these `y`. -/
def MeasurableSelection.Stmt : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ι : Type) [Fintype ι]
    (F : Set (Y × (ι → ℝ))), IsClosed F →
      MeasurableSet {y | ∃ w, (y, w) ∈ F} ∧
      ∃ s : Y → ι → ℝ, Measurable s ∧ ∀ y, (∃ w, (y, w) ∈ F) → (y, s y) ∈ F

end HDHC
