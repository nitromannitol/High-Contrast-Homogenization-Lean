module

public import HDHC.Defs.Walk.Iteration

/-!
# Splitting an average
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.17)-abs, for the first time and for the later ones. -/
def SplitAverage.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (T₀ : ℝ), 1 ≤ T₀ →
      ∀ π : (Fin d → ℤ) → ℝ, IsAverageWeight π → ∀ b : Sample d S → ℝ, Measurable b →
        MemLp b 2 E.law →
        E.incrLevel p T₀ 0 ≤ E.spread p T₀ π 0 b +
          ENNReal.ofReal (2 / (d * T₀)) * E.averageVar p π T₀ ∧
        ∀ j, E.incrLevel p T₀ (j + 1) ≤ E.spread p T₀ π (j + 1) b +
          ENNReal.ofReal (2 / (d * dyadicTime T₀ (j + 1))) *
            (E.averageVar p π (dyadicTime T₀ (j + 1)) + E.averageVar p π (dyadicTime T₀ j))

end HDHC
