import HDHCPlane.Defs.Data

/-!
# Change of units in the input

Item T2.

Inputs: RescaledLaw.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- If `p:input` holds for the law of `𝐚` with the matrix `ā`, then it holds for the law of
`t (𝐚 - H)`, `t > 0` and `H` skew, with the matrix `t (ā - H)` and the same constants. All random
objects are the same functions of the sample. -/
def InputRescaling.Stmt : Prop :=
  ∀ (κ C : ℝ) (m : ℕ) (M : ℝ≥0∞ → ℝ) (Pi : ℝ) (P : Measure (CoeffSpace 2))
    (S S' : CoeffSpace 2 → ℝ) (I : InputData) (t : ℝ) (ht : 0 < t) (H : Mat 2) (hH : IsSkewMat H),
    IsInput κ C m M Pi P S I → (∀ a, S' (rescaleCoeff t ht H hH a) = S a) →
      ∃ I' : InputData, I'.abar = t • (I.abar - H) ∧
        (∀ a, rescaleCoeff t ht H hH a ∈ I'.Ω ↔ a ∈ I.Ω) ∧
        (∀ a, I'.X (rescaleCoeff t ht H hH a) = I.X a) ∧
        (∀ a, I'.phi (rescaleCoeff t ht H hH a) = I.phi a) ∧
        IsInput κ C m M Pi (P.map (rescaleCoeff t ht H hH)) S' I'

end HDHC.Plane
