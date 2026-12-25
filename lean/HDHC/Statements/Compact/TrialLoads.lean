module

public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Compact.FirstList

/-!
# The corrected loads of the trial

C22, items 3 and 5, and the supports. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C22, items 3 and 5: the loads `CutData.load` have random corrections with supports in
`x₀ + (2K)^G₀ R A_U B(0,1)`, and their prices and areas are, in the mean, at most the volume of
`x₀ + R A_U B(0,1)` up to the loss. The exponent `G₀` comes before the constants of DEC and before
`δ`. Inputs: `RandomLoads` at the time `t = U R²`, at the level `Z_i` for the terms of the chain and
at `W` for the last load; `DifferenceCost`, `PotentialPrice` for `q = 1` and `q = 1 + ζ`,
`PotentialMoments`, `FieldRegularity`, `FieldBounds`, `LevelDecay`, `MeanComparison`. -/
def TrialLoads.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    0 < η → η < 1 → 0 < Δ → 6 * Δ < (2 * β - 1) * η → β * η ≤ β - 1 / 2 → η < 2 * g →
    CompactBound d 𝔟 E₀ β e m₀ → HasGain d 𝔟 E₀ β e m₀ η g →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
      (G : ℕ → Level d n S), IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw → IsFirstList 𝔟 V c η N₁ F G →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ → ∀ (x₀ : Vec d) (θ : Vec d → ℝ),
        let R := F.radius β e E K * F.U ^ (-(3 * Δ))
        let X := listCut F β e E K N₁ G ρ χ θ b u₁ u₂
        IsCutoff (R • F.A) x₀ (m₀ + d + 3) θ →
        ∃ (y : Sample d S → Option (Fin N₁ × Bool) → Contact d n → ℝ)
          (j : Sample d S → Option (Fin N₁ × Bool) → (Fin d → ℤ) → Terminal d n → ℝ),
          (∀ᵐ x ∂V.law, ∀ k, IsCorrection (cellsMeeting (ellipsoid x₀ (((2 * K) ^ G₀ * R) • F.A)))
            (y x k) (j x k)) ∧
          ∀ k,
            let cost : Sample d S → ℝ≥0∞ := fun x =>
              loadCost F x (F.U * R ^ 2)⁻¹ ((X x).load k) (y x k) (j x k)
            AEMeasurable cost V.law ∧ ∫⁻ x, cost x ∂V.law ≤
              lossFactor K F.U C δ * volume (ellipsoid x₀ (R • F.A))

end HDHC
