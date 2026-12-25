module

public import HDHC.Defs.Cell.Contacts
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The Robin maps are measurable, by one rule for all cells

The other half of R1(d), on the means of `u`, is `ForwardMeanMeasurable.Stmt`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- At every mesh there is one measurable function `rule` of the field in the cell `C_0` that gives
the Robin map of every cell `C_z`, applied to the translated field. The map of `C_z` is measurable
for the σ-field of the restriction of the field to `C_z`. -/
def RobinMeasurable.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (n : ℕ), ∃ rule : CoeffSpace d → CellMap d n,
    Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] rule ∧
    ∀ z : Fin d → ℤ, (∀ a : CoeffSpace d, IsCellRobinMap a.field z (rule (translateCoeff z a))) ∧
      Measurable[coeffSigma d (unitCell z).toSet] fun a => rule (translateCoeff z a)

end HDHC
