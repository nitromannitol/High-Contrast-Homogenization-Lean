import HDHC.Defs.Assumptions
import HDHCPlane.Defs.Data

/-!
# Theorem D of AKL in our terms

Source: `HCPoly.polynomial_homogenization`, `HCPoly/MainResults.lean:347`, with `d = 2`.

Inputs: HCPoly.polynomial_homogenization, Dictionary/Law, the five statements of
Dictionary/Analysis, ScaleMoments.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- For a law with (P1)-(P3), in the original units, Theorem D gives the data of `p:input`. The
constants `κ`, `C`, `m` depend on `γ`; the constants `M` of the moments on `γ` and `K`. The matrix
`ā` is that of the original law. -/
def TheoremD.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ (κ C : ℝ) (m : ℕ), 0 < κ ∧ κ ≤ 1 / 4 ∧ 1 ≤ C ∧
    ∀ K : ℝ, 1 < K → ∃ M : ℝ≥0∞ → ℝ,
      ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
        SatisfiesP123 P E₀ γ K Ψ S →
          ∃ I : InputData, IsInput κ C m M (referenceContrast E₀) P S I

end HDHC.Plane
