module

public import HDHC.Defs.Walk.Iteration

/-!
# The abstract iteration
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.14)-abs. The exponents `a_0 < … < a_N` and `b` are fixed before all constants; `c` depends on
`𝔰` only, and `δ₁ = s_n / (16 - s_n)`, the value of the proof. The numbers `O, Ξ, η` and the weights
`π` come after `K`, the law, `U` and `T₀`. The voltage is unique up to a random constant. -/
def IterationLimit.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d → ∃ c : ℝ, ∀ (N : ℕ) (a : ℕ → ℝ), IsBootExponents N a →
    ∀ b : ℝ, 1 ≤ b → ∃ (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (c₄ : ℝ),
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ (p : Vec d) (T₀ : ℝ), U ≤ T₀ → T₀ ≤ (2 * K * U) ^ b →
      ∀ (π : ℕ → ℕ → (Fin d → ℤ) → ℝ) (O Ξ : ℕ → ℕ → ℝ) (η : ℕ → ℝ),
        IsIterationData E p T₀ N a π O Ξ η →
        ∃ u, IsIterationLimit E K U (a N) T₀ p c cw (a N / (16 - a N)) c₄ u ∧
          ∀ u', IsIterationLimit E K U (a N) T₀ p c cw (a N / (16 - a N)) c₄ u' →
            ∀ᵐ x ∂E.law, ∀ y y', u' x y - u' x y' = u x y - u x y'

end HDHC
