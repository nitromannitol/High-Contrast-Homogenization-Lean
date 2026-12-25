module

public import HDHC.Defs.FoundationMaps

/-!
# The bound (2.1), almost surely in all cells
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Almost surely, for every unit cell `C_z`: the weight `H_{C_z}` is finite, it is at least one as
a real number, and the field in the units of Section 2 and its transpose satisfy (2.1) on `C_z`
with `D = √(4 Π)` and this real number. -/
def NormalizedBoundAE.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ)
    (S : CoeffSpace d → ℝ) (H₀ : Mat d), SatisfiesP123 P E₀ γ K Ψ S →
      ∀ (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀),
        ∀ᵐ a ∂P, ∀ z : Fin d → ℤ,
          cellWeight E₀ γ (unitCell z) a < ⊤ ∧ 1 ≤ (cellWeight E₀ γ (unitCell z) a).toReal ∧
          HasDescendantBound γ √(4 * referenceContrast E₀)
            (cellWeight E₀ γ (unitCell z) a).toReal (unitCell z)
            (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a) ∧
          HasDescendantBound γ √(4 * referenceContrast E₀)
            (cellWeight E₀ γ (unitCell z) a).toReal (unitCell z)
            (transposeCoeff (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a))

end HDHC
