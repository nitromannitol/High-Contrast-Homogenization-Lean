module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.Three.Basic

/-!
# The gain at one length in three dimensions
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC20d with C18.3, for the two fields: at the length `S_U` itself the means of `F` and of `J -
K_U F` over `L_U` are smaller than the root mean square by the power `U^{-κ/6}`. This holds for
every kernel in `𝔎_{h+1}`, `h + 1 = m₀ + 5`, and every `E ≥ E₀(1/2, c)`. The passage from the cell
samples to the fields costs `U^{1 - 2β + δ}`, which is smaller, as `2β - 1 ≥ 5120 κ`. -/
def GainOneLength.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (m₀ : ℕ), 2000 ≤ 𝔟.compare →
    IsThreshold 3 𝔟 E₀ → IsShape β (1 / 2) → 2 ≤ m₀ → CompactBound 3 𝔟 E₀ β (1 / 2) m₀ →
    ∀ ρ : Vec 3 → ℝ, IsBump ρ → ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 2) c ≤ E → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ χ : Vec 3 → ℝ, IsKernel (m₀ + 5) χ → ∀ x : Vec 3,
      let L := F.L β (1 / 2) E K
      meanNormSq V (fun s => F.A *ᵥ kernelMean χ L (minGrad b u₁ u₂ s) x) ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (1 - threeKappa β / 3)) ∧
      meanNormSq V (fun s => F.A⁻¹ *ᵥ kernelMean χ L
          (fun y => minFlux F ρ b u₁ u₂ s y - F.Km *ᵥ minGrad b u₁ u₂ s y) x) ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(threeKappa β / 3)))

end HDHC
