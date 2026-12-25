module

public import HDHC.Defs.Cube.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The matrix of the cube problem is measurable in the rates

Node D2.8-wp.
-/

@[expose] public section

namespace HDHC

/-- Each entry of `M_{Λ,L}` agrees, on the fields of maps that are irreducible networks on `F`, with
a Borel function of the entries of the maps on `F`. The function is defined on all fields,
so it can be composed with maps that are irreducible networks almost surely only. -/
def CubeMeasurable.Stmt : Prop :=
  ∀ (d n : ℕ) [NeZero d] (F : Finset (Fin d → ℤ)), F.Nonempty → ∀ α β : BlockCoord d,
    ∃ m : (F → CellMap d n) → ℝ, Measurable m ∧
      ∀ Λ : (Fin d → ℤ) → CellMap d n,
        (∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) →
          blockMatEntry (cubeMatrix Λ F) α β = m fun z => Λ z.1

end HDHC
