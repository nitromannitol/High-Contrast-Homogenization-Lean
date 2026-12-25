module

public import HDHC.Defs.Foundation

/-!
# The weight of the cell at the origin
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Under (P3), almost surely `H_{C_0} ≤ (3 max(1, 𝓢))^γ`. -/
def CellWeightOrigin.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ)
    (S : CoeffSpace d → ℝ), CoarseEllipticity P E₀ γ K Ψ S →
      ∀ᵐ a ∂P, cellWeight E₀ γ (unitCell 0) a ≤ ENNReal.ofReal ((3 * max 1 (S a)) ^ γ)

end HDHC
