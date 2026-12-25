module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The local bound of the energy for the original network

Node E39, `U = R`; Proposition E39, proof for `U = R`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E39: `HasLocalEnergy` for the levels with Robin maps. `J` is the sum of the entropy densities
of two exit problems in `𝖡₆(y)`. Inputs: `EntropyIdentity`, `PlatePrice`, `ExitNorm` for the given
array of coefficients, transferred to the law of the samples, `ThinScales`. The entropies do not
depend on the values at the exits, hence not on `x₀`. -/
def LocalEnergyRobin.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ (prof : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
        HasRobinMeans q.γ D.V D.F → HasLocalEnergy prof D

end HDHC
