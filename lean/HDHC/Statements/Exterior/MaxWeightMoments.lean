module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The maximal weight in a large ball

Walk (6.16), used in E45 and E50.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- Every power of the maximum of the weights at distance at most `U^16` from `x₀` is one-tame. The
ball has polynomially many cells. Input: `LossMoments` with `T = U`. -/
def MaxWeightMoments.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ w : ℝ, 0 ≤ w → ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → HasLossProfile prof D.K D.F.U (fun x => D.maxWeight x ^ w) 1 D.V.law

end HDHC
