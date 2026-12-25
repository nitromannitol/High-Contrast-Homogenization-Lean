import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Lemma `l:interp`: fourth moments

Inputs: Hölder (Mathlib).
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S26, `l:interp`. Let `n = 2 + ⌈3/κ⌉`, `κ ≤ α ≤ 3/5` and `A, B, ϱ ≥ 1`. If `‖f‖_{L²} ≤ A ϱ^{-α}`
and `‖f‖_{Lⁿ} ≤ B ϱ^{-κ}`, then `𝔼 f⁴ ≤ A² B⁴ ϱ^{-2α-κ}`. -/
def FourthMoment.Stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) (κ α A B ϱ : ℝ),
    AEStronglyMeasurable f P → 0 < κ → κ ≤ 1 / 4 → κ ≤ α → α ≤ 3 / 5 → 1 ≤ A → 1 ≤ B → 1 ≤ ϱ →
    eLpNorm f 2 P ≤ ENNReal.ofReal (A * ϱ ^ (-α)) →
    eLpNorm f ((2 + ⌈3 / κ⌉₊ : ℕ) : ℝ≥0∞) P ≤ ENNReal.ofReal (B * ϱ ^ (-κ)) →
      ∫⁻ a, ENNReal.ofReal (f a ^ 4) ∂P ≤ ENNReal.ofReal (A ^ 2 * B ^ 4 * ϱ ^ (-2 * α - κ))

end HDHC.Plane
