module

public import HDHC.Defs.Compact.Fields

/-!
# Means of the two fields over long ellipsoids
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18f, second form, for every `d ≥ 3` and every shape: for the lengths `S_U ≤ l ≤ (2KU)^M` the
means of `F` and of `J - K_U F` over `l A_U` have second moments `≲ U (S_U / l)^{min(d-2, 2)}` and
`≲ (S_U / l)^{min(d-2, 2)}`, in the norms given by `A_U` and `A_U⁻¹`. This is the form in which AC16
uses it; the first form, for the cell samples of C18, is a step of the proof. -/
def LongWaves.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ c E M : ℝ, 1 ≤ c → E₀ e c ≤ E → 1 ≤ M →
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ l : ℝ, F.radius β e E K ≤ l → l ≤ (2 * K * F.U) ^ M →
    ∀ χ : Vec d → ℝ, IsKernel (m₀ + d + 2) χ → ∀ x : Vec d,
      let g := (F.radius β e E K / l) ^ min ((d : ℝ) - 2) 2
      meanNormSq V (fun s => F.A *ᵥ kernelMean χ (l • F.A) (minGrad b u₁ u₂ s) x) ≤
        lossFactor K F.U C δ * ENNReal.ofReal (F.U * g) ∧
      meanNormSq V (fun s => F.A⁻¹ *ᵥ kernelMean χ (l • F.A)
          (fun y => minFlux F ρ b u₁ u₂ s y - F.Km *ᵥ minGrad b u₁ u₂ s y) x) ≤
        lossFactor K F.U C δ * ENNReal.ofReal g

end HDHC
