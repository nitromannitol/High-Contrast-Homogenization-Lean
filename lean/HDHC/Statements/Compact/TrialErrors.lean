module

public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Compact.FirstList

/-!
# The terms of the trial at flat price

C22, items 2, 4, 6, 7 and the area. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C22, items 2, 4, 6, 7 and the area term of `Y⁰`, on every cell `z` and with a power `r` of its
weight. `L` is a Lipschitz constant of the residual voltage. The number `N₀` depends on the
parameters before it only. Inputs: `DifferenceCost`, `PotentialPrice` (slope), `PotentialMoments`,
`FaceValues`, `ResidualVoltage`, `FieldBounds`, `FieldRegularity`, `LossMoments`, `LevelDecay`,
`MeanComparison`, and a Sobolev bound of the supremum over a cell by the derivatives of order at
most `d` in the mean square. -/
def TrialErrors.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    0 < η → η < 1 → 0 < Δ → 6 * Δ < (2 * β - 1) * η → β * η ≤ β - 1 / 2 → η < 2 * g →
    CompactBound d 𝔟 E₀ β e m₀ → HasGain d 𝔟 E₀ β e m₀ η g →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ r δ : ℝ, 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
      (G : ℕ → Level d n S), IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw → IsFirstList 𝔟 V c η N₁ F G →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ → ∀ (x₀ : Vec d) (θ : Vec d → ℝ),
        let R := F.radius β e E K * F.U ^ (-(3 * Δ))
        let X := listCut F β e E K N₁ G ρ χ θ b u₁ u₂
        IsCutoff (R • F.A) x₀ (m₀ + d + 3) θ →
        ∀ z : Fin d → ℤ, ∃ L : Sample d S → ℝ,
          let error : Sample d S → ℝ≥0∞ := fun x =>
            ENNReal.ofReal (V.weight (x z) ^ r * (X x).cellError z (L x))
          let area : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal ((F.U * R ^ 2)⁻¹) *
            ENNReal.ofReal (areaNormSq (cellVolt ((X x).voltage (X x).meanPot) z))
          (∀ᵐ x ∂V.law, 0 ≤ L x ∧ HasLipBound ((X x).residualMean z) (L x)) ∧
          (AEMeasurable error V.law ∧ ∫⁻ x, error x ∂V.law ≤ lossFactor K F.U C δ) ∧
          AEMeasurable area V.law ∧ ∫⁻ x, area x ∂V.law ≤ lossFactor K F.U C δ

end HDHC
