module

public import HDHC.Defs.Exterior.Class

/-!
# The mean fields at the last lengths, all spectra
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E25a, (9.4), as bounds for second moments, with `D = S_U U^{2η₉}` and `W = U^{1-η₉}`: for `S_W ≤
l ≤ U^M`, every kernel in `𝔎_{h+1}`, `h = m₀ + d + 1`, and every point. The exponent `M` comes
before the loss. -/
def LastFields.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 4 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → 2 ≤ m₀ → CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ c E M δ : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E → 0 < δ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
    IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ (l : ℝ) (χ : Vec d → ℝ) (y : Vec d), IsKernel (m₀ + d + 2) χ →
      W.radius Exterior.bet (1 / 4) E K ≤ l → l ≤ F.U ^ M →
      let D := F.radius Exterior.bet (1 / 4) E K * F.U ^ (2 * Exterior.eta)
      let f := fun x => kernelMean χ (l • W.A) (minGrad b u₁ u₂ x) y
      let j := fun x => kernelMean χ (l • W.A) (minFlux F ρ b u₁ u₂ x) y
      meanNormSq V (fun x => W.A *ᵥ f x) ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U * D ^ 2 / l ^ 2) ∧
        meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U / W.U * D ^ 2 / l ^ 2) ∧
        ∫⁻ x, ENNReal.ofReal (F.form (f x, j x)) ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (D ^ 2 / l ^ 2)

end HDHC
