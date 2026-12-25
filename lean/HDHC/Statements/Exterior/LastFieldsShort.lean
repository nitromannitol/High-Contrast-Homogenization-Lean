module

public import HDHC.Defs.Exterior.Class

/-!
# The mean fields at the last lengths, large first eigenvalue
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E25b: if (9.3) holds for the class `𝒩` and `m_U^+ > U^{1-θ₀}`, then for `U ≥ (2K)^C` and
`S_W ≤ l ≤ 2 S_U U^{s₀/2}` the first two bounds of (9.4) hold with `√W` in place of `D`. All lengths
of the second list are in this range. The bound `2 S_U U^{s₀/2} ≤ 2 U^{1/2+s₀}` is `LastTime`. -/
def LastFieldsShort.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ m : ℕ) (𝒩 : LevelClass d), 4 ≤ d →
    2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ → HasVarianceBound d 𝔟 E₀ 𝒩 m →
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ c E δ : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E → 0 < δ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
    IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) → 𝒩 n S V K F →
    (2 * K) ^ C ≤ F.U → F.U ^ (1 - Exterior.the) < opNorm F.M →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ (l : ℝ) (χ : Vec d → ℝ) (y : Vec d), IsKernel (max m (m₀ + d + 2)) χ →
      W.radius Exterior.bet (1 / 4) E K ≤ l →
      l ≤ 2 * (F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2)) →
      let f := fun x => kernelMean χ (l • W.A) (minGrad b u₁ u₂ x) y
      let j := fun x => kernelMean χ (l • W.A) (minFlux F ρ b u₁ u₂ x) y
      meanNormSq V (fun x => W.A *ᵥ f x) ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U * W.U / l ^ 2) ∧
        meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U / l ^ 2)

end HDHC
