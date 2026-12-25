module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Defs.Exterior.ThinBox

/-!
# Decay in one sample

The decay lemma.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E45d, first claim. For almost every sample the energies and the masses of the four solutions
`u`, `w`, `u'`, `w'` decay faster than every power of the distance from `x₀`, also with a power of
the weights. The constant depends on the sample. So all sums in E45 converge absolutely. Inputs:
the hitting bound (5.5).2, `CellEnergyBound`, T3.12a; for the cut they need only a speed mass. -/
def SampleDecay.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' : ℕ), 1 ≤ c →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ C : ThinCut D, IsCut c k' C → ∀ (ρ : ℕ) (w : ℝ) (j : ℕ), 0 ≤ w →
        ∀ᵐ x ∂D.V.law, ∃ M : ℝ, ∀ z,
          D.nearCost ρ w x z + D.nearEnergy ρ w x z ≤
            ENNReal.ofReal (M / (1 + ‖intVec z - D.x₀‖) ^ j) ∧
          C.cost (C.restrict x) z + C.energy ρ (C.restrict x) z ≤ M / (1 + ‖intVec z - D.x₀‖) ^ j

end HDHC
