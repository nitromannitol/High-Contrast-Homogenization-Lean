module

public import HDHC.Defs.Foundation

/-!
# Theorem `t:plane`, the bound on `Θ_L`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The first bound of Theorem `t:plane`: `d = 2`, `Θ_L - 1 ≤ C Π^{p_*} / L` with `p_*(γ) ≥ 1` and
`C(γ, K)`. -/
def ContrastBoundPlane.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
    ∃ p : ℝ, 1 ≤ p ∧ ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            ∀ L : ℕ, Odd L → sampleContrast P L - 1 ≤ C * referenceContrast E₀ ^ p / L

end HDHC
