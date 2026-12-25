module

public import HDHC.Defs.Walk.Iteration

/-!
# Lemma 6.2
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- Lemma 6.2, in the form for all `d ≥ 3` and every first time in `[1, 2] · B^20 U^θ₀`. The
exponent `σ` is larger than `a`; the constants `cw`, `c₄` depend also on `k`. -/
def LimitVoltage.Stmt : Prop :=
  ∀ (d : ℕ) (a : ℝ), 3 ≤ d → 0 < a → a < min 1 (((d : ℝ) - 2) / 2) →
    ∃ σ δ₁ : ℝ, a < σ ∧ σ < 1 ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (s : WalkConst) (θ₀ : ℝ), ((d : ℝ) + 1) / (d - 2) < θ₀ → ∃ c ks : ℝ, ∀ k : ℝ, ks ≤ k →
    ∃ (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (c₄ : ℝ),
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ (p : Vec d) (T₀ : ℝ), ((2 * K) ^ k) ^ (20 : ℝ) * U ^ θ₀ ≤ T₀ →
      T₀ ≤ 2 * (((2 * K) ^ k) ^ (20 : ℝ) * U ^ θ₀) →
        ∃ u, IsIterationLimit E K U σ T₀ p c cw δ₁ c₄ u

end HDHC
