module

public import HDHC.Defs.Compact.Decay

/-!
# The two continuous fields: identities -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- C4.1, C4.2: the fields `F` and `J` are stationary, `J` is a finite sum of smooth fields `J_z`
near each point and is divergence free in the sense of distributions, the identity (7.5) for the
pairing of `J_z` with a gradient, the integral of `J_z`, and the means over the unit cell are zero.
-/
def FieldIdentities.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ → ∀ ρ : Vec d → ℝ, IsBump ρ →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      let H : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := fun x => pairCurrent F (u₁ x) (u₂ x) x
      let cell : Set (Vec d) := closedCell d
      (∀ z, ∀ᵐ x ∂V.law, (∀ᵐ y ∂(volume : Measure (Vec d)),
          minGrad b u₁ u₂ (shiftSample z x) y = minGrad b u₁ u₂ x (y + intVec z)) ∧
        ∀ y, minFlux F ρ b u₁ u₂ (shiftSample z x) y = minFlux F ρ b u₁ u₂ x (y + intVec z)) ∧
      (∀ᵐ x ∂V.law, ∀ z, ContDiff ℝ ∞ (cellFlux ρ b.2 (H x z) z) ∧
        (∀ y, (∀ y' ∈ cell, 1 ≤ eucDist y (intVec z + y')) → cellFlux ρ b.2 (H x z) z y = 0) ∧
        ∫ y, cellFlux ρ b.2 (H x z) z y = cellMoment (H x z) - b.2 ∧
        ∀ θ : Vec d → ℝ, ContDiff ℝ ∞ θ →
          ∫ y, fderiv ℝ θ y (cellFlux ρ b.2 (H x z) z y) =
            ∑ i, (H x z i - flatCurrent b.2 i) * kernelMean ρ 1 θ (intVec z + i.point)) ∧
      (∀ᵐ x ∂V.law, ∀ θ : Vec d → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        ∫ y, fderiv ℝ θ y (minFlux F ρ b u₁ u₂ x y) = 0) ∧
      ∫ x, (∫ y in cell, minGrad b u₁ u₂ x y) ∂V.law = 0 ∧
      ∫ x, (∫ y in cell, minFlux F ρ b u₁ u₂ x y) ∂V.law = 0

end HDHC
