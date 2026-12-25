module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.Three.Basic

/-!
# The two ratios in the bound of the variance
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- AC20c. `Λ_Z` is a level as in `ComparisonLevel`, `l = ⌈U^{1/2 + ρ}⌉`, and `t` is comparable to
`T_* U^{2κ}`, `T_* = U S_U²`. Then the grid is admissible for the hitting bound, and for `H_l =
(2K)^{C₁} det A_Z (l³ + t l / Z)` and `V_S = S_U³ det A_U` both `H_l / V_S` and `(√U / l) (t /
T_*)^{3/2}` are at most a power of `U` with the stated negative exponent. -/
def ComparisonRatios.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (N : ℕ) (c E C₁ : ℝ), 2000 ≤ 𝔟.compare →
    IsThreshold 3 𝔟 E₀ → IsShape β (1 / 2) → 1 ≤ c → E₀ (1 / 2) c ≤ E → 0 ≤ C₁ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level 3 n S, IsLevel V c F →
      IsChainBelow V 𝔟.compare c N F G → (2 * K) ^ C ≤ F.U →
      (2 * K) ^ (-C₁) * F.U ^ (1 / 2 - threeRho β) ≤ G.radius β (1 / 2) E K →
      G.radius β (1 / 2) E K ≤ √F.U → G.U ≤ F.U ^ (1 / (2 * β)) →
      let r := F.radius β (1 / 2) E K
      let l : ℝ := threeSide β F.U
      ∀ t : ℝ, F.U * r ^ 2 * F.U ^ (2 * threeKappa β) ≤ t →
        t ≤ 2 * (F.U * r ^ 2 * F.U ^ (2 * threeKappa β)) →
        2 ≤ l ∧ G.radius β (1 / 2) E K ≤ l ∧ √G.U ≤ l ∧
        (2 * K) ^ C₁ * G.A.det * (l ^ 3 + t * l / G.U) / (r ^ 3 * F.A.det) ≤
          (2 * K) ^ C * F.U ^ (2 * threeRho β + 2 * threeKappa β - threeGap β) ∧
        √F.U / l * (t / (F.U * r ^ 2)) ^ (3 / 2 : ℝ) ≤
          (2 * K) ^ C * F.U ^ (3 * threeKappa β - threeRho β)

end HDHC
