module

public import HDHC.Defs.Compact.Fields

/-!
# Gain at long lengths -/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC

/-- C19a, for `D_* = S_U U^{-δ/10}`. The range `S_W ≤ r ≤ S_W (2KU)^M` contains that of the text, `r
≤ U^M`, since `S_W ≥ 1`; it also contains `r = S_W` for small `U`, which C19b needs. Both bounds are
squared. -/
def LongMeans.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    4 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → β ≤ 3 → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ →
    let δ := min (1 / 40) ((2 * β - 1) / 20)
    ∀ η : ℝ, 0 < η → η ≤ δ / 1000 → ∀ ρ : Vec d → ℝ, IsBump ρ →
    ∀ c E M : ℝ, 1 ≤ c → E₀ e c ≤ E → 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - η) →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r →
        r ≤ W.radius β e E K * (2 * K * F.U) ^ M →
        IsKernel (m₀ + d + 2) χ →
        let D := F.radius β e E K * F.U ^ (-(δ / 10))
        ENNReal.ofReal (r ^ 2) * meanNormSq V
            (fun x => W.A *ᵥ kernelMean χ (r • W.A) (minGrad b u₁ u₂ x) y) ≤
          ENNReal.ofReal ((2 * K) ^ C * (F.U * D ^ 2)) ∧
        ENNReal.ofReal (r ^ 2) * meanNormSq V (fun x => W.A⁻¹ *ᵥ kernelMean χ (r • W.A)
            (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y) ≤
          ENNReal.ofReal ((2 * K) ^ C * (F.U / W.U * D ^ 2))

end HDHC
