module

public import HDHC.Defs.Exterior.ThinBox

/-!
# Measurability of the costs and energies

Setup.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The solution, the observation `F₀`, the local costs and the energies are measurable functions
of the sample. Input: `WalkMeasurable`; all sums over cells are finite, because the data have
finite support. -/
def SampleRegularity.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → Measurable D.value ∧ (∀ y, Measurable fun x => D.volt x y) ∧
        (∀ z, Measurable fun x => D.cost x z) ∧ ∀ k z, Measurable fun x => D.energy k x z

end HDHC
