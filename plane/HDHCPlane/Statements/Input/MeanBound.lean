import HDHC.Defs.Assumptions
import HDHCPlane.Defs.Basic

/-!
# The bound of `𝔼 A(Q_L)`

Inputs: UnitsGood, ScaleMoments, ResponseCells, RescaledLaw.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S8 (iv), the bounds: `𝔼 A(Q_L; 𝐚ⁿ) ≤ C(K) √Π I` and `Θ_L ≤ C(K) Π` for odd `L`. That `𝔼 A(Q_L)`
exists and is positive definite is `FiniteResponse.proof`, for the original law, and
`RescaledLaw.proof` for `𝐚ⁿ`. The constant does not depend on `γ`. -/
def MeanBound.Stmt : Prop :=
  ∀ K : ℝ, 1 < K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (γ : ℝ) (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
      SatisfiesP123 P E₀ γ K Ψ S → ∀ L : ℕ, Odd L →
        (∀ (H₀ : Mat 2) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀)
          (b : BlockVec 2),
          blockForm (meanResponse (P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1))
            (centeredCube 2 L).toSet) b ≤
              C * √(referenceContrast E₀) * (vecNormSq b.1 + vecNormSq b.2)) ∧
        sampleContrast P L ≤ C * referenceContrast E₀

end HDHC.Plane
