module

public import HDHC.Defs.Walk.Pairs

/-!
# Stationary solutions exist in both orientations
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- For `d ≥ 3` and an admissible mass the hypothesis `HasSolutions` of (6.19)-(6.23) holds. So the
matrices `T_U`, `K_U` exist, by `MeanPrice.Stmt`. -/
def StartSolutions.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 3 ≤ d → ∃ c₀ : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      E.HasSolutions K U c₀

end HDHC
