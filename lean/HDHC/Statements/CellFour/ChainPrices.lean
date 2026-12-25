module

public import HDHC.Defs.Cell.RefinedNodes

/-!
# Comparison along a branch with a general constant
-/

@[expose] public section

namespace HDHC

/-- `LevelPrices.Stmt` with a general constant: if `Λ_0, …, Λ_k` are maps at decreasing levels, and
consecutive ones compare with the constant `κ`, then with `Q_V = 𝒬_{Λ_V} / √V`: `Q_W ≤ κ^k Q_U`,
`Q_U ≤ κ^k (W/U) Q_W` and `S_U ≤ κ^k √(W/U) S_W`, where `W = V_0`, `U = V_k`. -/
def ChainPrices.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (κ : ℝ) (k : ℕ) (V : ℕ → ℝ) (Λ : ℕ → Matrix X X ℝ), 0 ≤ κ →
    (∀ j ≤ k, 1 ≤ V j) → (∀ j < k, IsCompared κ (V (j + 1)) (V j) (Λ (j + 1)) (Λ j)) →
    (∀ f : X → ℝ, energy (Λ k) f ≤ κ ^ k * √(V 0 / V k) * energy (Λ 0) f) ∧
    ∀ f h : X → ℝ, IsZeroTotal h →
      price (Λ 0) f h / √(V 0) ≤ κ ^ k * (price (Λ k) f h / √(V k)) ∧
      price (Λ k) f h / √(V k) ≤ κ ^ k * (V 0 / V k) * (price (Λ 0) f h / √(V 0))

end HDHC
