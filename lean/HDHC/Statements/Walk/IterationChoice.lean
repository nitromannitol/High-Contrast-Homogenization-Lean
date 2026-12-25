module

public import HDHC.Defs.Walk.Iteration

/-!
# The choice of the weights in Lemma 6.2

Second part.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- For `d ≥ 3`, `0 < a < min(1, (d-2)/2)` and `θ₀ > (d+1)/(d-2)` the hypotheses of the abstract
iteration hold at every first time `T₀ ∈ [1, 2] · B^20 U^θ₀`, `B = (2K)^k`, `k ≥ k_*`, with
exponents that depend on `d` and `a` only and `s_n > a`. For `d ≥ 4`, `θ₀ = 3` is allowed. -/
def IterationChoice.Stmt : Prop :=
  ∀ (d : ℕ) (a : ℝ), 3 ≤ d → 0 < a → a < min 1 (((d : ℝ) - 2) / 2) →
    ∃ (N : ℕ) (σ : ℕ → ℝ), IsBootExponents N σ ∧ a < σ N ∧
    ∀ (s : WalkConst) (θ₀ : ℝ), ((d : ℝ) + 1) / (d - 2) < θ₀ → ∃ ks : ℝ, ∀ k : ℝ, ks ≤ k →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ (p : Vec d) (T₀ : ℝ), ((2 * K) ^ k) ^ (20 : ℝ) * U ^ θ₀ ≤ T₀ →
      T₀ ≤ 2 * (((2 * K) ^ k) ^ (20 : ℝ) * U ^ θ₀) →
        ∃ (π : ℕ → ℕ → (Fin d → ℤ) → ℝ) (O Ξ : ℕ → ℕ → ℝ) (η : ℕ → ℝ),
          IsIterationData E p T₀ N σ π O Ξ η

end HDHC
