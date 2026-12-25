module

public import HDHC.Defs.Compact.Decay

/-!
# The two continuous fields: bounds
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C4.3, (7.6): the essential supremum of `F` on a cell, the oscillation `‖φ - Φ(z)‖_{ω, C_z}` and
the derivatives of `J_z` have second moments `≲ U`, also with a power `r` of the weight of a cell at
distance at most `r₀`, and a moment of an order `p₁ > 2` that is polynomial. Here `p₁` is chosen
before the order `k` of the derivative. The fields are measurable. -/
def FieldBounds.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ → ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ (k r₀ : ℕ) (r δ : ℝ), 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      (∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y) ∧
      Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2) ∧
      ∀ (j : Fin k → Fin d) (z z' : Fin d → ℤ), z' ∈ latticeBox r₀ z →
        let X : Sample d S → ℝ≥0∞ := fun x =>
          essSup (fun y => ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)))
              (volume.restrict {y | y - intVec z ∈ closedCell d}) +
            ENNReal.ofReal (areaNormSq fun i => (u₁ x + u₂ x) (glue z i) -
              vecDot b.1 (glue z i).point - potential b.1 (u₁ x + u₂ x) (intVec z)) +
            ⨆ y, ENNReal.ofReal (vecNormSq
              (coordDeriv 1 j (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z) y))
        ∫⁻ x, ENNReal.ofReal (V.weight (x z') ^ r) * X x ∂V.law ≤
            lossFactor K F.U C δ * ENNReal.ofReal F.U ∧
          lqNorm (p₁ / 2) X V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ C)

end HDHC
