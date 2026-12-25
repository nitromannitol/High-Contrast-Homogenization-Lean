module

public import HDHC.Defs.Assumptions
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The four main theorems

In the three upper bounds the constants are chosen in the order `d, γ` (and `ε`), then `C₀` or
`p_*`, then `K`, then `C`, and then the law with `E₀`, `Ψ`, `𝓢`, and `L` or `σ`. Each bound on `Θ_L`
comes with `HasFiniteResponse`: the expectation in (1.3) is finite, which the paper asserts, and
positive definite, which its block notation there presupposes. Without this clause the bound could
concern the value zero of a divergent integral. `SatisfiesP123` contains `0 ≤ γ < 1` and `K > 1`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- `d ≥ 4`, `Θ_L - 1 ≤ C Π / L` and `L_σ ≤ C Π / σ` with `C(d, γ, K) ≤ (2K)^{C₀(d, γ)}`. -/
def UpperBoundHigh.Stmt : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
        ∀ (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            (∀ L : ℕ, Odd L →
              HasFiniteResponse P (centeredCube d L).toSet ∧
                sampleContrast P L - 1 ≤ C * referenceContrast E₀ / L) ∧
            ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
              sampleLength P σ ≤ ENNReal.ofReal (C * referenceContrast E₀ / σ)

/-- `d = 2`, `Θ_L - 1 ≤ C Π^{p_*} / L` and `L_σ ≤ C Π^{p_*} / σ` with `p_*(γ) ≥ 1` and `C(γ, K) <
∞`. -/
def UpperBoundPlane.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
    ∃ p : ℝ, 1 ≤ p ∧ ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            (∀ L : ℕ, Odd L →
              HasFiniteResponse P (centeredCube 2 L).toSet ∧
                sampleContrast P L - 1 ≤ C * referenceContrast E₀ ^ p / L) ∧
            ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
              sampleLength P σ ≤ ENNReal.ofReal (C * referenceContrast E₀ ^ p / σ)

/-- `d = 3`, for every `ε > 0`, `Θ_L - 1 ≤ C Π^{1+ε} / L` and `L_σ ≤ C Π^{1+ε} / σ` with `C(ε, γ, K)
≤ (2K)^{C₀(ε, γ)}`. -/
def UpperBoundThree.Stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
        ∀ (P : Measure (CoeffSpace 3)) (E₀ : BlockMat 3) (Ψ : ℝ → ℝ) (S : CoeffSpace 3 → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            (∀ L : ℕ, Odd L →
              HasFiniteResponse P (centeredCube 3 L).toSet ∧
                sampleContrast P L - 1 ≤ C * referenceContrast E₀ ^ (1 + ε) / L) ∧
            ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
              sampleLength P σ ≤ ENNReal.ofReal (C * referenceContrast E₀ ^ (1 + ε) / σ)

/-- For every `d ≥ 2`, `0 ≤ γ < 1`, `K > 1` and `Π ≥ 3` there is a field `𝐚` of period one in every
coordinate direction whose law (the point mass at `𝐚`) satisfies (P1)-(P3) with reference contrast
`Π` and has `Θ_L - 1 ≥ Π / (128 L)` for every odd `L ≥ 1`. -/
def LowerBound.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ K : ℝ, 1 < K → ∀ Pi₀ : ℝ, 3 ≤ Pi₀ →
    ∃ a : CoeffSpace d, (∀ z : Fin d → ℤ, translateCoeff z a = a) ∧
      ∃ (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
        SatisfiesP123 (Measure.dirac a) E₀ γ K Ψ S ∧
        referenceContrast E₀ = Pi₀ ∧
        ∀ L : ℕ, Odd L →
          HasFiniteResponse (Measure.dirac a) (centeredCube d L).toSet ∧
            Pi₀ / (128 * L) ≤ sampleContrast (Measure.dirac a) L - 1

end HDHC
