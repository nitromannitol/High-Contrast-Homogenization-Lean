module

public import HDHC.Defs.Cell.Contacts

/-!
# The bound (2.1) and the σ-field of a translated cell

Used
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The bound (2.1) on the cell `C_z` is the bound for the translated field on the cell at the
origin, and the translated field in that cell is a measurable function of the field in `C_z`. -/
def CellTranslation.Stmt : Prop :=
  ∀ (d : ℕ) (z : Fin d → ℤ),
    (∀ (γ ρ H : ℝ) (a : CoeffSpace d), HasDescendantBound γ ρ H (unitCell z) a →
      HasDescendantBound γ ρ H (unitCell 0) (translateCoeff z a)) ∧
    Measurable[coeffSigma d (unitCell z).toSet, coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet]
      (translateCoeff (d := d) z)

end HDHC
