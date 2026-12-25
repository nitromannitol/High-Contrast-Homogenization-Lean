module

public import HDHC.Defs.Network.Reduction

/-!
# A network is a sum of permutations

With permutations in place of simple directed cycles.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Every network is a combination of the networks `1 - P_σ` of permutations with nonnegative
coefficients. (With `c` the largest diagonal entry, `(c - Λ) / c` is doubly stochastic, and
Birkhoff's theorem applies.) -/
def NetworkDecomposition.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Λ : Matrix X X ℝ), IsNetwork Λ →
    ∃ w : Equiv.Perm X → ℝ, (∀ σ, 0 ≤ w σ) ∧ Λ = ∑ σ, w σ • permNetwork σ

end HDHC
