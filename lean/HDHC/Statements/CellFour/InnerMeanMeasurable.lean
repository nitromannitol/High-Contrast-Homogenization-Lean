module

public import HDHC.Defs.Cell.RefinedNodes
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The means of the forward extension are measurable
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- There is one measurable function of the field in the cell at the origin that gives the matrix
of the means `f ↦ (F_D)_D` over all nodes. -/
def InnerMeanMeasurable.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (n b N : ℕ),
    ∃ rule : CoeffSpace d → Matrix (InnerNode d b N) (Terminal d n) ℝ,
      Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] rule ∧
        ∀ a : CoeffSpace d, IsInnerMean a.field (rule a)

end HDHC
