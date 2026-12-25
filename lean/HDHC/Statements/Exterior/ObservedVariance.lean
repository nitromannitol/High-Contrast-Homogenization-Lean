module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Compact.SampleVariance
public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Walk.Variance

/-!
# The bound for the samples from the variance of the observations
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The step of C18.2c, with any bound `B` for the variances in place of the bound of C18.2a: if the
observations `𝓕(u_t)` of all test loads of price at most one at the level `W`, for all slopes with
`|A_U p|² ≤ U` and both orientations, have variance at most `B`, then `R_{r,W} ≤ C B` plus the
remainder of C18.2b. For the solutions `u_±` of the minimizing pair of a load with `𝒢_U(b) = 1` one
has `|A_U p_±|² = U e_± ≤ U`, `e_+ + e_- = 1 / 2`; the mean of `𝓕(u_+) + 𝓕(u_-)` is the term with
the load `b` in `sampleVariance`. -/
def ObservedVariance.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (N : ℕ) (M δ a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 ≤ M → 0 < δ →
      0 < a → 0 < δ₁ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsChainBelow V 𝔟.compare c N F W →
      ∀ T₀ : ℝ, 1 ≤ T₀ → HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d) (j : ℕ), W.radius β e E K ≤ r →
        r ≤ (2 * K * F.U) ^ M → IsKernel (m₀ + d + 2) χ →
        let t := dyadicTime T₀ j
        F.U * W.radius β e E K ^ 2 ≤ t → t ≤ (2 * K * F.U) ^ M →
        ∀ B : ℝ≥0∞,
          (∀ σ ∈ ({1, -1} : Set ℝ), ∀ b₁ : BlockVec d, W.form (b₁.1, σ • b₁.2) ≤ 1 →
            ∀ p : Vec d, vecNormSq (F.A *ᵥ p) ≤ F.U →
              let 𝓦 := if σ = 1 then F.walkEnv V m κ₀ else (F.walkEnv V m κ₀).transpose
              ProbabilityTheory.evariance
                (𝓦.observe F.U p t (testFlux (sampleWeight χ (r • W.A) y) b₁)) V.law ≤ B) →
          sampleVariance V F W b u₁ u₂ r χ y ≤
            ENNReal.ofReal C * B + lossFactor K F.U C δ * ENNReal.ofReal ((T₀ / t) ^ a)

end HDHC
