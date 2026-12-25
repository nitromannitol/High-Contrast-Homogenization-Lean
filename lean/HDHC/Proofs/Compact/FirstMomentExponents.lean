module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-!
# The exponents in the first moment at a smaller radius
-/

@[expose] public section

namespace HDHC

/-- The choice of the length `N₁` of the first list in C22; every larger number is allowed too, so
that several items can share one list. The number `N₀` depends on `β, η, Δ` and on the
exponent `C₂₀` of `DifferenceCost` only, so it comes before `c` and `E`. With `R' = S_U U^{-3Δ}` and
`W = U^{1-η}`, the conclusions are the powers of `U` in the items of the proof: the cutoff
(`S_Z ≤ R'`, `√U ≤ R'`), items 3, 4, 6 and 7, and the area term. Item 5 is `η ≤ 2g`. -/
theorem firstMoment_exponents {β η Δ C₂₀ : ℝ} (hC : 0 ≤ C₂₀) (hη : 0 < η)
    (h1 : 6 * Δ < (2 * β - 1) * η) (h3 : β * η ≤ β - 1 / 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ →
      3 * Δ - β * η ≤ 0 ∧ 1 / 2 ≤ β - 3 * Δ ∧
      6 * Δ + 2 * C₂₀ / N₁ - (2 * β - 1) * η ≤ 0 ∧
      1 + 2 * C₂₀ / N₁ - 2 * (β - 3 * Δ) ≤ 0 ∧
      1 - 2 * β * (1 - η) ≤ 0 ∧
      1 + 2 * C₂₀ / N₁ + (6 * Δ - 2 * β * η) - 2 * (β - 3 * Δ) ≤ 0 ∧
      2 * C₂₀ / N₁ + 6 * Δ - 2 * β * η ≤ 0 := by
  have hgap : 0 < (2 * β - 1) * η - 6 * Δ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C₂₀ / ((2 * β - 1) * η - 6 * Δ))
  have hβ : (2 * β - 1) * η ≤ 2 * β - 1 := by nlinarith
  refine ⟨N + 1, by omega, fun N₁ hN₁ => ?_⟩
  have hN1 : (N : ℝ) + 1 ≤ N₁ := by exact_mod_cast hN₁
  have hN0 : (0 : ℝ) < N₁ := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hle : 2 * C₂₀ / N₁ ≤ (2 * β - 1) * η - 6 * Δ := by
    rw [div_le_iff₀ hN0]
    rw [div_le_iff₀ hgap] at hN
    nlinarith
  have h0 : 0 ≤ 2 * C₂₀ / N₁ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end HDHC
