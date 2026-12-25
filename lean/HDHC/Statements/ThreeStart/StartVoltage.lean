module

public import HDHC.Defs.Walk.Variance
public import HDHC.Defs.Walk.Iteration

/-!
# Passing to the stationary voltage in three dimensions

Replaced.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.1: Lemma 6.2 for `d = 3` with the first time `T₀ = B^20 U^5`, `B = (2K)^k`. It is an
instance of `LimitVoltage.Stmt`; the exponent is `σ > a`, and the bounds with weights and the
moment `1 + δ₁` are fields of `IsIterationLimit`. By `StationaryCancellation.Stmt` the differences
of `u` do not depend on `a` and `k`. -/
def StartVoltage.Stmt : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 / 2 → ∃ σ δ₁ : ℝ, a < σ ∧ σ < 1 ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ s : WalkConst, ∃ c ks : ℝ, ∀ k : ℝ, ks ≤ k → ∃ (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (c₄ : ℝ),
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ p : Vec 3, ∃ u,
        IsIterationLimit E K U σ (((2 * K) ^ k) ^ (20 : ℝ) * U ^ (5 : ℝ)) p c cw δ₁ c₄ u

end HDHC
