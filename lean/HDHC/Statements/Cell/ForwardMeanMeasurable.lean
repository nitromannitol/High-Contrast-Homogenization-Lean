module

public import HDHC.Defs.Cell.Contacts

/-!
# The means of the forward extension are measurable

In Parts A-C nothing uses it; it is meant for the interior averages of Part D.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- For a fixed voltage and a fixed triadic descendant `D` of `C_0`, the mean on `D` of the forward
extension is a measurable function of the field in `C_0`. In the cell `C_z` it is the same function
of the translated field. -/
def ForwardMeanMeasurable.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (n : ℕ) (f : Terminal d n → ℝ) (D : Cube d),
    IsTriadicDescendant (unitCell 0) D →
    ∃ mean : CoeffSpace d → ℝ, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] mean ∧
      ∀ (a : CoeffSpace d) (z : Fin d → ℤ) (u : H1Function (unitCell z).toSet) (g : Vec d → ℝ),
        IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field f u g →
          volumeAverage (D.affineImage (intVec z) 1).toSet u.toFun = mean (translateCoeff z a)

end HDHC
