module

public import HDHC.Defs.Compact.Cutoff

/-!
# Face integrals and values at the center
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace HDHC

/-- C11d: the face integrals of a smooth field `V` against the flat current of its value at the
center of the cell. -/
def FaceValues.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (V : Vec d → Vec d) (z : Fin d → ℤ),
    ContDiff ℝ ∞ V →
      currentNormSq (fun a : Terminal d n => faceFlux V z a - flatCurrent (V (intVec z)) a) ≤
        c * ∑ a : Terminal d n, contactArea d n * ∫ t in closedCell d, ∫ s in (0 : ℝ)..1,
          ∑ i, vecNormSq (fderiv ℝ V (intVec z + s • squarePoint a t) (Pi.single i 1))

end HDHC
