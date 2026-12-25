module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The separating voltages as values of voltage gradients

No coefficient field occurs.
-/

@[expose] public section

namespace HDHC

/-- Let (4.7) be nonpositive on every permutation network, for one test of the parent with `ẑ` and
one test with `y_i` of each child, `N = k(l)`. Let `M² ≥ δ_T² + Σ δ_i²`, and let `z = ẑ` on the
terminals have the area norm at most `K M` and `|ẑ(p)| ≤ K M` at one node `p` of depth 1. For `B ≥
c` there are voltage gradients `u_0, …, u_N`, 2-Lipschitz in the voltage, with `u_N(x, z(x)) =
f_c(x)` at the terminals and, with `β = c K / (B l)`, `|u_j(x,a) - u_j(y,a)| ≤ β 2^j |x - y| (M +
|a|)`, `|(u_j - u_{j-1})(x_D,a)| ≤ β 2^j |a - ẑ(p_D)|`. All centered parts together have the area
norm at most `c K M`. The constant depends on `d` only. -/
def RecoveredVoltages.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n b N : ℕ) (ι : Type) [Fintype ι] (B l : ℝ) (li : ι → ℝ), c ≤ B → 1 ≤ l →
      N = nodeDepth l → (∀ i, 1 ≤ li i ∧ li i ≤ l) →
      ∀ O : NodeObstruction d n b N ι, O.IsObstruction B l li →
        ∀ (M K : ℝ) (p₀ : InnerNode d b N), 0 ≤ M → 1 ≤ K → p₀.depth = 1 →
          O.D.δ ^ 2 + ∑ i, (O.Di i).δ ^ 2 ≤ M ^ 2 →
          areaNormSq (onTerminals O.zh) ≤ (K * M) ^ 2 → ‖O.zh (Sum.inr p₀)‖ ≤ K * M →
            ∃ u : ℕ → Vec d → Volt O.mc → Volt O.mc,
              (∀ x : Terminal d n, u N x.point (O.zh (Sum.inl x)) = O.D.fc (Sum.inl x)) ∧
              (∀ j ≤ N, IsTestFunction (c * K / (B * l) * 2 ^ j) 2 M (u j)) ∧
              (∀ (p : InnerNode d b N) (a : Volt O.mc),
                ‖u p.depth p.point a - u (p.depth - 1) p.point a‖ ≤
                  c * K / (B * l) * 2 ^ p.depth * ‖a - O.zh (Sum.inr p)‖) ∧
              areaNormSq (onTerminals O.D.fc) + ∑ i, areaNormSq (onTerminals (O.Di i).fc) ≤
                (c * K * M) ^ 2

end HDHC
