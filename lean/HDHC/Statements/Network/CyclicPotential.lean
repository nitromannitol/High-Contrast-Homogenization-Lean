module

public import HDHC.Defs.Network.Reduction

/-!
# A convex function with prescribed subgradients
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (4.8): if `Σ_x ⟨v(x) + θ(x), v(x) - v(σ x)⟩ ≤ 0` for every permutation `σ`, then there is a
finite function `𝓗` such that `𝓗 - |·|²/2` is convex and `-θ(x)` is a subgradient of `𝓗` at `v(x)`
for every `x`. The sum is the coefficient `E(v) + ⟨θ, · v⟩` of the network of `σ`; it equals the sum
over the edges `x → σ x` of `|v(y) - v(x)|²/2 - θ(x) · (v(y) - v(x))`. -/
def CyclicPotential.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (v θ : X → Volt m),
    (∀ σ : Equiv.Perm X, pairing (permNetwork σ) (fun x => v x + θ x) v ≤ 0) →
      ∃ H : Volt m → ℝ, ConvexOn ℝ Set.univ (fun u => H u - ‖u‖ ^ 2 / 2) ∧
        ∀ (x : X) (u : Volt m), H (v x) - inner ℝ (θ x) (u - v x) ≤ H u

end HDHC
