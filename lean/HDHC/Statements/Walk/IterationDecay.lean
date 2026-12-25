module

public import HDHC.Defs.Walk.Iteration

/-!
# The iteration: decay of the numbers

First step of the proof of node (6.14)-abs.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- Step 1 of (6.14)-abs: `x_j ≤ ϑ(s_n) 2^{-s_n j} N_J²` and `N_J² ≤ (16/9) 𝒟(u_{T_0}) < ∞`. No
admissible mass is needed. -/
def IterationDecay.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (N : ℕ) (a : ℕ → ℝ), 1 ≤ d → IsBootExponents N a →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (T₀ : ℝ), 1 ≤ T₀ →
      ∀ (π : ℕ → ℕ → (Fin d → ℤ) → ℝ) (O Ξ : ℕ → ℕ → ℝ) (η : ℕ → ℝ),
        IsIterationData E p T₀ N a π O Ξ η →
        E.meanEnergy (E.volt p T₀) < ∞ ∧ ∀ J, E.energyMax p T₀ J ≤
            ENNReal.ofReal (16 / 9) * E.meanEnergy (E.volt p T₀) ∧
          ∀ j ≤ J, E.corrLevel p T₀ j ≤
            ENNReal.ofReal (bootTarget (a N) * 2 ^ (-(a N * j))) * E.energyMax p T₀ J

end HDHC
