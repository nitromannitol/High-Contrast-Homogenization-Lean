module

public import HDHC.Defs.Foundation

/-!
# `Π ≥ 1`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Under (P3) the reference contrast is at least one. Stationarity and independence are not
used. -/
def ReferenceContrastGeOne.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ)
    (S : CoeffSpace d → ℝ), IsProbabilityMeasure P → CoarseEllipticity P E₀ γ K Ψ S →
      1 ≤ referenceContrast E₀

end HDHC
