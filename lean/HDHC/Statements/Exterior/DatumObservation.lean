module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The observation of the solution with a bounded datum
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E42.3. `F_b` and `F₀` differ by a negligible amount in `L²`, and so do `F₀` and `F₀` cut off at
`U^{3α}`, because `F₀` is `U^{3α/2}`-tame. Only the power `U^{-1}` is used. Inputs: `TotalCosts`,
`FarCosts`, `AdjointObservation`, and the decay of `w` in one sample. -/
def DatumObservation.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
        AEStronglyMeasurable D.observed D.V.law ∧ AEStronglyMeasurable D.value D.V.law ∧
        ∫⁻ x, ENNReal.ofReal ((D.observed x - D.value x) ^ 2) ∂D.V.law ≤
          ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-1 : ℝ)) ∧
        ∫⁻ x, ENNReal.ofReal ((D.value x -
            Exterior.clip (D.F.U ^ (3 * Exterior.alp)) (D.value x)) ^ 2) ∂D.V.law ≤
          ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-1 : ℝ))

end HDHC
