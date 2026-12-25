module

public import HDHC.Defs.Foundation

/-!
# Theorem `r:1.1`, the bound on `Θ_L`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The first bound of Theorem `r:1.1`: `d ≥ 4`, `Θ_L - 1 ≤ C Π / L` with
`C(d, γ, K) ≤ (2K)^{C₀(d, γ)}`. -/
def ContrastBoundHigh.Stmt : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
        ∀ (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            ∀ L : ℕ, Odd L → sampleContrast P L - 1 ≤ C * referenceContrast E₀ / L

end HDHC
