module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Measurability of the primed objects
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- The primed observation, costs and energies are measurable functions of the array outside the
gaps, and `F'` is square integrable: `|F'|² ≤ μ ‖w'‖² μ ‖f₀‖²`, (6.3) with zero correction, and the
moments of the weights. No bound is claimed here. Inputs: `WalkMeasurable`, `CorrectionPrice`,
`AdjointObservation`. -/
def CutRegularity.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k : ℕ), 1 ≤ c →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ C : ThinCut D, IsCut c k C →
        Measurable C.value ∧ MemLp C.value 2 C.law ∧
        (∀ z, Measurable fun X => C.cost X z) ∧ ∀ k' z, Measurable fun X => C.energy k' X z

end HDHC
