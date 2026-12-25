import HDHC.Proofs.Closing.RandomScale
import HDHCPlane.Proofs.Main

/-!
# The upper bound in the plane for a scale `𝓢` with randomness of its own

The step from a scale that is a function of the field is `HDHC.RandomScale.satisfiesP123` of the
package `lean`.
-/

open MeasureTheory

namespace HDHC.RandomScale

/-- Theorem `t:plane`, `d = 2`, for a random field and a random scale on any probability space. -/
theorem upperBoundPlane (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ K : ℝ, 1 < K → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (field : Ω → CoeffSpace 2)
        (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : Ω → ℝ), RandomScaleP123 ℙ field E₀ γ K Ψ S →
          (∀ L : ℕ, Odd L → HasFiniteResponse (ℙ.map field) (centeredCube 2 L).toSet ∧
            sampleContrast (ℙ.map field) L - 1 ≤ C * referenceContrast E₀ ^ p / L) ∧
          ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
            sampleLength (ℙ.map field) σ ≤ ENNReal.ofReal (C * referenceContrast E₀ ^ p / σ) :=
  upperBoundPlane_of UpperBoundPlane.proof γ hγ hγ1

end HDHC.RandomScale
