module

public import HDHC.Defs.Three.FirstSize

/-!
# The first time of the record calculation
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18e: DEC holds for every first time `T₀` in `[1, 2] T_* U^κ`, `T_* = U S_U²`, and every `a <
min(1, (d-2)/2)`, for every `U ≥ 1`. The form is that of `FirstDecay`, with an earlier first time.
It is an instance of the iteration (6.14)-abs; for `U ≤ (2K)^C` it follows from `FirstDecay`, and
from `AffineEnvironment` for the finitely many earlier times. Inputs: `MassTestVariance`,
`MassVariance`, `StationaryOscillation`, `IterationDecay`, `IterationLimit`, `FirstDecay`,
`AffineEnvironment`. -/
def EllipsoidDecay.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ (s : WalkConst) (κ a : ℝ), 0 < κ → κ < 1 → 0 < a →
    a < min 1 (((d : ℝ) - 2) / 2) →
    ∃ (C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → ∀ T₀ : ℝ,
      F.U * F.radius β e E K ^ 2 * F.U ^ κ ≤ T₀ →
      T₀ ≤ 2 * (F.U * F.radius β e E K ^ 2 * F.U ^ κ) →
        HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw


end HDHC
