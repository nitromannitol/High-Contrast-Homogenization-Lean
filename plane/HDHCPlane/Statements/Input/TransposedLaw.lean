import HDHC.Defs.Assumptions
import HDHC.Defs.FoundationMaps

/-!
# The law of the transposed field

Item T1. It is stated for every
dimension.

Inputs: responseForm_transpose, ContrastFormula.
-/

open MeasureTheory

namespace HDHC.Plane

/-- `T E T` with `T (p, q) = (p, -q)`. -/
def flipBlock {d : ℕ} (E : BlockMat d) : BlockMat d :=
  ⟨E.upperLeft, -E.upperRight, -E.lowerLeft, E.lowerRight⟩

/-- The map `𝐚 ↦ 𝐚ᵀ` preserves the σ-field of every set and commutes with integer translations. The
law of `𝐚ᵀ` satisfies (P1), (P2) and (P3) with `T E₀ T`, the same `γ, K, Ψ` and `Π`, and the source
scale `𝓢(𝐚)`. If `𝔼 A(Q)` is finite, so is that of `𝐚ᵀ`, it is `T 𝔼 A(Q) T`, and `Θ_L` is the
same. -/
def TransposedLaw.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∀ U : Set (Vec d), Measurable[coeffSigma d U, coeffSigma d U] (transposeCoeff (d := d))) ∧
    (∀ (n : Fin d → ℤ) (a : CoeffSpace d),
      transposeCoeff (translateCoeff n a) = translateCoeff n (transposeCoeff a)) ∧
    ∀ P : Measure (CoeffSpace d), IsProbabilityMeasure P →
      (∀ (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
        SatisfiesP123 P E₀ γ K Ψ S →
          SatisfiesP123 (P.map transposeCoeff) (flipBlock E₀) γ K Ψ (S ∘ transposeCoeff) ∧
          referenceContrast (flipBlock E₀) = referenceContrast E₀) ∧
      (∀ Q : Cube d, 0 < Q.side → HasFiniteResponse P Q.toSet →
        HasFiniteResponse (P.map transposeCoeff) Q.toSet ∧
        meanResponse (P.map transposeCoeff) Q.toSet = flipBlock (meanResponse P Q.toSet)) ∧
      ∀ L : ℕ, 0 < L → HasFiniteResponse P (centeredCube d L).toSet →
        sampleContrast (P.map transposeCoeff) L = sampleContrast P L

end HDHC.Plane
