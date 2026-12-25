module

public import HDHC.Defs.Compact.Decay

/-!
# The variance of sums of cell moments -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- C7g: the weight `ψ` is supported in a ball of radius `r ≤ √t`, `Σ |ψ| ≤ Θ` and `Σ ψ² ≤ q`. -/
def CellSumVariance.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (r Θ q : ℝ) (y ν : Vec d) (ψ : (Fin d → ℤ) → ℝ) (j : ℕ), 1 ≤ r → vecNormSq ν = 1 →
        (∀ z, r < eucDist (intVec z) y → ψ z = 0) → ∑' z, |ψ z| ≤ Θ → ∑' z, ψ z ^ 2 ≤ q →
        let t := dyadicTime T₀ j
        F.U ≤ t → r ^ 2 ≤ t →
        ProbabilityTheory.evariance (fun x => ∑' z, ψ z *
            vecDot ν (cellSlope (cellVolt (u₁ x + u₂ x) z))) V.law +
          ProbabilityTheory.evariance (fun x => ∑' z, ψ z *
            vecDot ν (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z))) V.law ≤
          lossFactor K t C δ * ENNReal.ofReal (F.U * (F.U * t * q + Θ ^ 2 * (T₀ / t) ^ a))

end HDHC
