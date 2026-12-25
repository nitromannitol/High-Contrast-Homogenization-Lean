module

public import HDHC.Defs.Foundation

/-!
# The bound (2.1)
-/

@[expose] public section

namespace HDHC

/-- For a field with `H_Q ≤ h`, a minimizer `H₀` for `Λ₀` and the units of Section 2,
`A(Q') ≤ √R h r^{-γ} I` with `R = 4 Π` for all triadic descendants `Q'` of `Q`, of side `r`. This is
a statement on one sample. -/
def NormalizedBound.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (E₀ : BlockMat d) (γ : ℝ) (H₀ : Mat d), IsSymmetricBlockMat E₀ →
    BlockPosDef E₀ → ∀ (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀)
      (Q : Cube d) (a : CoeffSpace d) (h : ℝ), 0 < Q.side →
      cellWeight E₀ γ Q a ≤ ENNReal.ofReal h →
        HasDescendantBound γ √(4 * referenceContrast E₀) h Q
          (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a)

end HDHC
