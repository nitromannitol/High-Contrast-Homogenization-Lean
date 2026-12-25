module

public import HDHC.Defs.Cell.RefinedNodes

/-!
# The scales (3.8)
-/

@[expose] public section

namespace HDHC

/-- There are scales with (3.8), and for them, with `r_j = 3^{-a j}`, `h_j = 3^{-b j}`, every
partial sum of `2^j (r_j^{(1-γ)/2} + r_j⁻¹ h_j^{1-γ})` over `j ≥ 1` is at most 2. Moreover `l ≤
2^{k(l)} ≤ 2 l`. -/
def NodeScalesExist.Stmt : Prop :=
  (∀ (d : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 → ∃ a b : ℕ, IsNodeScales d γ a b) ∧
  (∀ (d : ℕ) (γ : ℝ) (a b : ℕ), 0 ≤ γ → γ < 1 → IsNodeScales d γ a b → ∀ N : ℕ,
    ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ j * (mesh (a * j) ^ ((1 - γ) / 2) +
      (mesh (a * j))⁻¹ * mesh (b * j) ^ (1 - γ)) ≤ 2) ∧
  ∀ l : ℝ, 1 ≤ l → l ≤ 2 ^ nodeDepth l ∧ (2 : ℝ) ^ nodeDepth l ≤ 2 * l

end HDHC
