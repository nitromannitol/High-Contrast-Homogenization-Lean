module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The modified conductor
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E43. For every phase and all widths the modified mass exists, as a measurable function of the
array outside the gaps, and has the properties of `IsCut`. The constant `c` and the radius `k` do
not depend on the widths and the phase. Inputs: `LevelOneCompanion` for the maps in the collars,
`CompanionInstances`, `PlateVoltage` and `EquilibriumFunction` for the plates, `PlateMassSpeed`; the
rates are bounded by a multiple of `√U κ₀`. -/
def CutExists.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧ ∀ r₀ r₁ : ℕ, 2 ≤ r₀ →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ lam : ℝ, ∃ C : ThinCut D,
        C.lam = lam ∧ C.r₀ = r₀ ∧ C.r₁ = r₁ ∧ IsCut c k C

end HDHC
