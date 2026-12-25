module

public import HDHC.Defs.Compact.Oscillation

/-!
# Means of the two fields measured at a lower level -/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC

/-- C18.1 and C18.3: the error `R_{n,Z}` is bounded up to losses, and it bounds the means of `F` and
`J - K_Z F` over the ellipsoid `n A_Z B(0,1)`, `n = r`. -/
def LowerLevelMeans.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ (N : ℕ) (M δ : ℝ), 0 ≤ M → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      IsChainBelow V 𝔟.compare c N F W → ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → r ≤ (2 * K * F.U) ^ M →
        IsKernel (m₀ + d + 2) χ →
        let R := sampleVariance V F W b u₁ u₂ r χ y
        R ≤ lossFactor K F.U C δ ∧
        ENNReal.ofReal F.U⁻¹ * meanNormSq V
            (fun x => W.A *ᵥ kernelMean χ (r • W.A) (minGrad b u₁ u₂ x) y) +
          ENNReal.ofReal (W.U / F.U) * meanNormSq V (fun x => W.A⁻¹ *ᵥ kernelMean χ (r • W.A)
            (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y) ≤
          ENNReal.ofReal C * R + lossFactor K F.U C δ * ENNReal.ofReal (W.U / r ^ 2)

end HDHC
