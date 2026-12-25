module

public import HDHC.Defs.Compact.Decay

/-!
# First spatial averages
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C7: means of the two fields over balls of radius `l`, for every `t = 2^j T₀ ≥ max(U, l²)`. (7.8)
is the choice of the first `t ≥ T₀ (l / U)²`. -/
def FirstAverages.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ →
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (l : ℝ) (χ : Vec d → ℝ) (y : Vec d) (j : ℕ), 1 ≤ l → IsKernel 2 χ →
        let t := dyadicTime T₀ j
        F.U ≤ t → l ^ 2 ≤ t →
        meanNormSq V (fun x => kernelMean χ (l • 1) (minGrad b u₁ u₂ x) y) +
            meanNormSq V (fun x => kernelMean χ (l • 1) (minFlux F ρ b u₁ u₂ x) y) ≤
          lossFactor K t C δ *
            ENNReal.ofReal (F.U * (F.U * t * l ^ (-(d : ℝ)) + (T₀ / t) ^ a + (l ^ 2)⁻¹))

end HDHC
