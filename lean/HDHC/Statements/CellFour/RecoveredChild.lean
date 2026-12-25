module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The voltages of a child as minimizers

Proposition `c:p4.1i`, Steps 3 and 4 for one child.
-/

@[expose] public section

namespace HDHC

/-- Let the form of a child at the scale `l`, with nodes of depth at most `k` in its h-part, be
nonpositive on every permutation network. There are functions `w_j(x, q) = (wc, wh)`, the
minimizers of `𝓗_i(a) + q · a_c + Ψ_{i,j}(x, a)`, where the h-part of `Ψ_i` is left out for `j <
k`, such that
* `w_j` is 2-Lipschitz in `q`, and `wc_j(x, ·)` is a gradient;
* `w_j(x, y(x)) = g(x)` at all vertices if `j ≥ k`, and at a node of depth `i` if `i ≤ j + 1`;
* `|w_j(x, q) - w_j(x', q)| ≤ 2 |x - x'| B⁻¹ (l⁻¹ + 1_{k ≤ j}) (δ + |w_j(x', q)|)`;
* `w_j` does not depend on `j` for `j ≥ k` and for `j < k`, and for `i < k ≤ j` the two differ by
  at most `2 B⁻¹ |wh_j|`. -/
def RecoveredChild.Stmt : Prop :=
  ∀ (d n b N mc mh k : ℕ) (B l : ℝ), 4 ≤ B → 1 ≤ l → k ≤ N →
    ∀ (D : NodeTest d n b N mc mh) (y : RefinedVertex d n b N → Volt mc),
      D.IsAdmissible (B * l)⁻¹ k →
      (∀ σ : Equiv.Perm (RefinedVertex d n b N), D.load B y (permNetwork σ) ≤ 0) →
        ∃ (wc : ℕ → Vec d → Volt mc → Volt mc) (wh : ℕ → Vec d → Volt mc → Volt mh),
          (∀ j, ∀ x ∈ closedCell d, ∀ q q', ‖wc j x q - wc j x q'‖ ^ 2 +
            ‖wh j x q - wh j x q'‖ ^ 2 ≤ (2 * ‖q - q'‖) ^ 2) ∧
          (∀ j, IsVoltageGradient (wc j)) ∧
          (∀ j, k ≤ j → ∀ v, wc j v.point (y v) = D.fc v ∧ wh j v.point (y v) = D.fh v) ∧
          (∀ j (p : InnerNode d b N), p.depth ≤ j + 1 →
            wc j p.point (y (Sum.inr p)) = D.fc (Sum.inr p) ∧
            wh j p.point (y (Sum.inr p)) = D.fh (Sum.inr p)) ∧
          (∀ j, ∀ x ∈ closedCell d, ∀ x' ∈ closedCell d, ∀ q,
            √(‖wc j x q - wc j x' q‖ ^ 2 + ‖wh j x q - wh j x' q‖ ^ 2) ≤
              2 * eucDist x x' * B⁻¹ * (l⁻¹ + if k ≤ j then 1 else 0) *
                (D.δ + √(‖wc j x' q‖ ^ 2 + ‖wh j x' q‖ ^ 2))) ∧
          (∀ i j, (k ≤ i ↔ k ≤ j) → ∀ x ∈ closedCell d, ∀ q,
            wc i x q = wc j x q ∧ wh i x q = wh j x q) ∧
          ∀ i j, i < k → k ≤ j → ∀ x ∈ closedCell d, ∀ q,
            √(‖wc i x q - wc j x q‖ ^ 2 + ‖wh i x q - wh j x q‖ ^ 2) ≤ 2 * B⁻¹ * ‖wh j x q‖

end HDHC
