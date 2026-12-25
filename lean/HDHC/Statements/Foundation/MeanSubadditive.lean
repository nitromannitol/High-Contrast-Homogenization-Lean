module

public import HDHC.Defs.Foundation

/-!
# `𝔼 A(Q_L) ≤ 𝔼 A(Q_1)`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- For a stationary law with finite `𝔼 A(Q_1)` and odd `L`, `𝔼 A(Q_L)` is finite and at most
`𝔼 A(Q_1)`. -/
def MeanSubadditive.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)), IsProbabilityMeasure P → IsStationaryLaw P →
    HasFiniteResponse P (centeredCube d 1).toSet → ∀ L : ℕ, Odd L →
      HasFiniteResponse P (centeredCube d L).toSet ∧
      BlockMatLoewnerLE (meanResponse P (centeredCube d L).toSet)
        (meanResponse P (centeredCube d 1).toSet)

end HDHC
