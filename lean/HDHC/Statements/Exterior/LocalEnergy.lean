module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The local bound of the energy
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E39 and E40: `HasLocalEnergy` for all levels of Proposition 9.1. It follows from the two cases
of the class `𝔑₄`. -/
def LocalEnergy.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ (prof : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U → HasLocalEnergy prof D

end HDHC
