module

public import HDHC.Defs.Walk.Iteration

/-!
# The iteration for real numbers
-/

@[expose] public section


namespace HDHC

/-- (6.14)-num. The number `N J` is the square root of the maximum of `e_j`, `j ≤ J`. -/
def IterationNumbers.Stmt : Prop :=
  ∀ (n : ℕ) (s η x V D e N : ℕ → ℝ) (E₀ : ℝ), IsBootExponents n s → IsBootSmall n s η →
    (∀ i, 0 ≤ η i) → 0 ≤ E₀ → (∀ j, 0 ≤ x j ∧ 0 ≤ V j ∧ 0 ≤ D j ∧ 0 ≤ N j) →
    (∀ j, √(x j) ≤ ∑ i ∈ Finset.range (j + 1), 2 ^ (-((j : ℝ) - i) / 2) * √(V i)) →
    (∀ j, 1 ≤ j → D j ≤ x j / 8) →
    (∀ J, (∀ j ≤ J, e j ≤ N J ^ 2) ∧ ∃ j ≤ J, e j = N J ^ 2) →
    (∀ j, x j ≤ e j ∧ e j ≤ (√E₀ + ∑ i ∈ Finset.Icc 1 j, √(D i)) ^ 2 + x j) →
    (∀ i < n, ∀ (J : ℕ) (M : ℝ), 1 ≤ M → (∀ j ≤ J, x j ≤ M * 2 ^ (-(s i * j)) * N J ^ 2) →
      ∀ j ≤ J, V j ≤ M * η i * 2 ^ (-(s (i + 1) * j)) * N J ^ 2) →
    ∀ J, (∀ j ≤ J, x j ≤ bootTarget (s n) * 2 ^ (-(s n * j)) * N J ^ 2) ∧ N J ≤ 4 / 3 * √E₀

end HDHC
