module

public import HDHC.Defs.Walk.Environment

/-!
# The environment of the reversed walk
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The transposed environment satisfies the same hypotheses with the same constants. So every
statement for the walk holds for the reversed walk. -/
def EnvironmentTranspose.Stmt : Prop :=
  ∀ (d n : ℕ) (s : WalkConst) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
    E.IsEnvironment s K U → E.transpose.IsEnvironment s K U ∧
      (E.HasAdmissibleMass s U → E.transpose.HasAdmissibleMass s U)

end HDHC
