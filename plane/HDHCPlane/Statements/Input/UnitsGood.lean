import HDHC.Defs.Assumptions
import HDHCPlane.Defs.Basic

/-!
# The first good cubes

Inputs: NormalizedBound, ResponseRescaling.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S8 (ii). Almost surely, for every `n ∈ ℤ²`: the cube `n + Q_{3^i}` is `2 √Π`-good for `𝐚ⁿ`
whenever `3^i ≥ 𝓢(n) = 𝓢(τ_n 𝐚)`, and `n + Q_1` is `2 √Π H_n`-good for `𝐚ⁿ`, with `H_n = 3 max(1,
𝓢(n))`. -/
def UnitsGood.Stmt : Prop :=
  ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (γ K : ℝ) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
    SatisfiesP123 P E₀ γ K Ψ S → ∀ (H₀ : Mat 2) (hH₀ : IsReferenceMinimizer E₀ H₀)
      (ht : 0 < balanceFactor E₀),
      ∀ᵐ a ∂P, ∀ n : Fin 2 → ℤ,
        (∀ i : ℤ, S (translateCoeff n a) ≤ (3 : ℝ) ^ i →
          IsGood γ (2 * √(referenceContrast E₀)) (latticeCube n i)
            (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a)) ∧
        IsGood γ (2 * √(referenceContrast E₀) * (3 * max 1 (S (translateCoeff n a)))) (unitCell n)
          (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a)

end HDHC.Plane
