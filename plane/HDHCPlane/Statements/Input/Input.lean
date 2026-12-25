import HDHC.Defs.Assumptions
import HDHCPlane.Defs.Data

/-!
# Proposition `p:input`

The units are those.

Inputs: TheoremD, TransposedLaw, InputRescaling.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S9, `p:input`. The law of `𝐚ⁿ = c (𝐚 - H₀)` and the law of its transpose both have the data of
Theorem D, with the same `κ, C, m, M`, the same event `Ω₀` and the same radius `𝒳₀ ≥ max(1, 𝓢)`, as
functions of the sample. `Sn` is the source scale `𝓢` as a function of `𝐚ⁿ`. -/
def Input.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ (κ C : ℝ) (m : ℕ), 0 < κ ∧ κ ≤ 1 / 4 ∧ 1 ≤ C ∧
    ∀ K : ℝ, 1 < K → ∃ M : ℝ≥0∞ → ℝ,
      ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
        SatisfiesP123 P E₀ γ K Ψ S → ∀ (H₀ : Mat 2) (hH₀ : IsReferenceMinimizer E₀ H₀)
          (ht : 0 < balanceFactor E₀) (Sn : CoeffSpace 2 → ℝ),
          (∀ a, Sn (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a) = S a) →
          ∃ I I' : InputData,
            IsInput κ C m M (referenceContrast E₀)
              (P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1)) Sn I ∧
            IsInput κ C m M (referenceContrast E₀)
              ((P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1)).map transposeCoeff)
              (Sn ∘ transposeCoeff) I' ∧
            (∀ a, transposeCoeff a ∈ I'.Ω ↔ a ∈ I.Ω) ∧
            ∀ a, I'.X (transposeCoeff a) = I.X a

end HDHC.Plane
