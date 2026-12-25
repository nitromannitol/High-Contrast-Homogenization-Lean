module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

/-!
# The tail of a sum of independent bounded variables
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace HDHC

/-- For independent variables with values in `[0, M]` the probability of `Σ X ≥ s` is at most
`exp(2 Σ 𝔼 X / M - s / M)`, because `eˣ ≤ 1 + 2 x` on `[0, 1]`. -/
def BoundedSumTail.Stmt : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (M : ℝ), 0 < M → (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ M) → ∀ s : ℝ,
      P {ω | s ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp ((2 * ∑ i, ∫ ω, X i ω ∂P - s) / M))

end HDHC
