module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.Three.Basic

/-!
# The comparison level of the hitting bound
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- AC20a, for every `d ≥ 3` and the shape exponent `e = 1/2`. On a chain with the levels `U^{1 -
j/N}`, `N ≥ 5/ρ`, there is a level `Z < U` with `(2K)^{-C} U^{1/2 - ρ} ≤ S_Z ≤ U^{1/2}` and `Z ≤
U^{1/(2β)}`, if `U ≥ (2K)^C`. All members of the chain are in `𝔑(·; c)`, and `E ≥ E₀(1/2, c)` for
this `c`. The chain is numbered from the top: `G 0 = Λ_U`. -/
def ComparisonLevel.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (N : ℕ) (c E : ℝ), 3 ≤ d →
    2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β (1 / 2) → 5 ≤ threeRho β * N → 1 ≤ c →
    E₀ (1 / 2) c ≤ E → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ G : ℕ → Level d n S,
      (∀ j ≤ N, (G j).U = (G 0).U ^ (1 - j / N : ℝ) ∧ IsLevel V c (G j)) →
      (∀ j < N, IsReduction V 𝔟.compare (G (j + 1)) (G j)) → (2 * K) ^ C ≤ (G 0).U →
      ∃ j, 0 < j ∧ j ≤ N ∧
        (2 * K) ^ (-C) * (G 0).U ^ (1 / 2 - threeRho β) ≤ (G j).radius β (1 / 2) E K ∧
        (G j).radius β (1 / 2) E K ≤ √(G 0).U ∧ (G j).U ≤ (G 0).U ^ (1 / (2 * β))

end HDHC
