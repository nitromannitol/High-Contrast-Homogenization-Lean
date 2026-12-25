module

public import HDHC.Defs.Network.Price

/-!
# Comparison of the prices along a branch
-/

@[expose] public section

namespace HDHC

/-- Let `Λ_0, …, Λ_k` be maps at decreasing levels `W = V_0 > … > V_k = U ≥ 1` such that consecutive
ones compare as in (4.3). With `Q_V = 𝒬_{Λ_V} / √V`, `Q_W ≤ C^k Q_U` and `Q_U ≤ C^k (W/U) Q_W`,
where `C = 2000`; and `S_U ≤ 128^k √(W/U) S_W`. -/
def LevelPrices.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (k : ℕ) (V : ℕ → ℝ) (Λ : ℕ → Matrix X X ℝ),
    (∀ j ≤ k, 1 ≤ V j) → (∀ j < k, V (j + 1) < V j) →
    (∀ j < k, ∀ f : X → ℝ,
      energy (Λ (j + 1)) f ≤ 128 * √(V j / V (j + 1)) * energy (Λ j) f) →
    (∀ j < k, ∀ f h : X → ℝ, IsZeroTotal h →
      price (Λ (j + 1)) f h ≤ 2000 * √(V j / V (j + 1)) * price (Λ j) f h ∧
      price (Λ j) f h ≤ 2000 * √(V j / V (j + 1)) * price (Λ (j + 1)) f h) →
    (∀ f : X → ℝ, energy (Λ k) f ≤ 128 ^ k * √(V 0 / V k) * energy (Λ 0) f) ∧
    ∀ f h : X → ℝ, IsZeroTotal h →
      price (Λ 0) f h / √(V 0) ≤ 2000 ^ k * (price (Λ k) f h / √(V k)) ∧
      price (Λ k) f h / √(V k) ≤ 2000 ^ k * (V 0 / V k) * (price (Λ 0) f h / √(V 0))

end HDHC
