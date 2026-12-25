module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.Compact.Decay

/-!
# Higher moments of the potential terms

Node C21, the last assertion.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The polynomial bound behind the moment hypothesis of C3c in C21: the means of the two fields and
the functions `φ`, `σ` of one difference `(I - P') P`, with their derivatives in the coordinates of
any matrix `Λ`, have a moment of order `p₁ > 2` that is at most a power of `2KU`, if the matrices are
at most a power of `2KU`. The order `p₁` is chosen before the order `k` of the derivative. For
`P = I` the function `φ` is only Lipschitz, so then `k = 0` in its bound. -/
def PotentialMoments.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ → ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ (k : ℕ) (M₁ : ℝ), 0 ≤ M₁ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (o : Option (Mat d)) (L' K' Λ : Mat d),
        (∀ L ∈ insert L' o.toFinset, L.PosDef ∧ opNorm L + opNorm L⁻¹ ≤ (2 * K * F.U) ^ M₁) →
        IsSkewMat K' → (o = none → K' = 0) → opNorm K' + opNorm Λ ≤ (2 * K * F.U) ^ M₁ →
        ∀ (j : Fin k → Fin d) (y ν : Vec d), vecNormSq ν = 1 →
        let bound : (Sample d S → ℝ) → Prop := fun X =>
          lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (X x)) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ C)
        bound (fun x => vecNormSq (coordDeriv Λ j (kernelMean χ L' (minGrad b u₁ u₂ x)) y)) ∧
        bound (fun x => vecNormSq (coordDeriv Λ j (kernelMean χ L' (minFlux F ρ b u₁ u₂ x)) y)) ∧
        (o ≠ none ∨ k = 0 → bound fun x =>
          coordDeriv Λ j (meanDiff χ o L' (potential b.1 (u₁ x + u₂ x))) y ^ 2) ∧
        bound (fun x => vecNormSq (coordDeriv Λ j (fun y' => skewPotential χ L'
          (driftField χ o K' (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x)) y' *ᵥ ν) y))

end HDHC
