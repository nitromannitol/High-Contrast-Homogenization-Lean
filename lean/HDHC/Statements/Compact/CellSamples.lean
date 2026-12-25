module

public import HDHC.Defs.Compact.Decay

/-!
# Convolutions and cell samples
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C5, (7.7): a mean of `F` or `J` over an ellipsoid of shortest radius `l ≥ 1` is the sum of the
cell moments with the kernel at the centers of the cells, up to an error of size `√U / l`. All
bounds are for second moments. -/
def CellSamples.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ → ∀ ρ : Vec d → ℝ, IsBump ρ →
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (L : Mat d) (l : ℝ) (χ : Vec d → ℝ) (y : Vec d), L.PosDef → 1 ≤ l → HasRadiusGE L l →
        IsKernel 2 χ →
        let ψ : (Fin d → ℤ) → ℝ := fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z))
        meanNormSq V (fun x => kernelMean χ L (minGrad b u₁ u₂ x) y -
            ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1)) +
          meanNormSq V (fun x => kernelMean χ L (minFlux F ρ b u₁ u₂ x) y -
            ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2)) ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U / l ^ 2)

end HDHC
