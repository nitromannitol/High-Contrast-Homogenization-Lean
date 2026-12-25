module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The local bound of the energy for the reduced networks

Node E40, `U < R`; Proposition E39, proof for `U < R`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E40: `HasLocalEnergy` for the levels with a network with nodes. The exit problem is stopped at
the nodes of a collar. `J` is the sum of the entropy densities and the bound (10.9). Inputs:
`EntropyIdentity`, `PlatePrice`, `CollarDecay`, `Elimination`, `ThinScales`. The covariance of `J`
holds because `𝒯` is one function of the data of a cell. -/
def LocalEnergyNodes.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ (prof : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
        HasNodes q.b q.c₄ D.V D.F → HasLocalEnergy prof D

end HDHC
