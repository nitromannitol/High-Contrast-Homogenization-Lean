module

public import HDHC.Defs.Compact.Fields

/-!
# The first moment at a smaller radius
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C22. The order of the choices is: `β, m₀, e, η, g, Δ`, then the number `N` of reductions, then
`c` and `E ≥ E₀(e, c_N)`, then the exponent `G` of the support factor, then the loss `δ`. Here `N`
counts all reductions below `Λ_U`. The first list `Z_0 < … < Z_{N'} = W` of the text needs `N' + 1`
of them, so `N = N' + 1` and the class constant is `c_{N'+1}`. Nothing is claimed for `E₀(e, c) ≤ E
< E₀(e, c_N)`; `CompactOneRadius` recovers these `E`. -/
def FirstMomentSmaller.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (cN : ℝ → ℕ → ℝ) (β e η g Δ : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsChainConst d 𝔟 cN → IsShape β e →
    2 ≤ m₀ → 0 < η → η < 1 → 0 < Δ →
    6 * Δ < (2 * β - 1) * η → β * η ≤ β - 1 / 2 → η < 2 * g →
    CompactBound d 𝔟 E₀ β e m₀ → HasGain d 𝔟 E₀ β e m₀ η g →
    ∃ N : ℕ, ∀ c E : ℝ, 1 ≤ c → E₀ e (cN c N) ≤ E → ∃ G : ℝ, 0 ≤ G ∧
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d),
        let r := F.radius β e E K * F.U ^ (-(3 * Δ))
        IsCutoff (r • F.A) x₀ (m₀ + d + 3) θ →
        ∫⁻ x, localMin F x r x₀ θ b ((2 * K) ^ G) ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.form b)

end HDHC
