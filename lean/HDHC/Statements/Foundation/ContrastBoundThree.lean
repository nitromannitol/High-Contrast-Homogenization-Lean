module

public import HDHC.Defs.Foundation

/-!
# Theorem `t:three`, the bound on `Θ_L`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The first bound of Theorem `t:three`: `d = 3`, for every `ε > 0`, `Θ_L - 1 ≤ C Π^{1+ε} / L` with
`C(ε, γ, K) ≤ (2K)^{C₀(ε, γ)}`. -/
def ContrastBoundThree.Stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
        ∀ (P : Measure (CoeffSpace 3)) (E₀ : BlockMat 3) (Ψ : ℝ → ℝ) (S : CoeffSpace 3 → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            ∀ L : ℕ, Odd L → sampleContrast P L - 1 ≤ C * referenceContrast E₀ ^ (1 + ε) / L

end HDHC
