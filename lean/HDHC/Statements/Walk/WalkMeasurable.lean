module

public import HDHC.Defs.Walk.Chain
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable dependence of the walk on parameters
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- If the rates and the masses are measurable functions of a parameter `ω`, then so are the path
weights and all expectations of measurable functions of the path. -/
def WalkMeasurable.Stmt : Prop :=
  ∀ (ι V Ω : Type) [Countable ι] [Countable V] [MeasurableSpace Ω] (W : Ω → KilledWalk ι V),
    (∀ c x y, Measurable fun ω => (W ω).net.rate c x y) →
    (∀ x, Measurable fun ω => (W ω).mass x) →
    (Measurable fun ω => (W ω).clock) → (Measurable fun ω => (W ω).time) →
      (∀ x l, Measurable fun ω => (W ω).pathWeight x l) ∧
      (∀ q x L, Measurable fun ω => (W ω).lifetimesWeight q x L) ∧
      (∀ (x : V) (Φ : Ω → List (WalkStep ι V) → ℝ≥0∞), (∀ l, Measurable fun ω => Φ ω l) →
        Measurable fun ω => (W ω).lexpect x (Φ ω)) ∧
      ∀ (x : V) (Φ : Ω → List (WalkStep ι V) → ℝ), (∀ l, Measurable fun ω => Φ ω l) →
        Measurable fun ω => (W ω).expect x (Φ ω)

end HDHC
