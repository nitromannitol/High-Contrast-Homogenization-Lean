module

public import HDHC.Defs.Walk.Environment

/-!
# The isotropic oscillation bound
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.18)-osc: the oscillation of a solution of `𝖠v = m F` between the cells `0` and `z`, in the
mass norm. It needs an admissible mass. -/
def IsotropicOscillation.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (b δ q : ℝ), 1 ≤ d → 1 ≤ b → 0 < δ → 0 < q → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ (T : ℝ) (M : ℝ≥0∞) (v F : Sample d S → Contact d n → ℝ), U ≤ T →
      (∀ y, Measurable fun x => v x y) → (∀ y, Measurable fun x => F x y) →
      HasStationaryDiff E.law v → IsStationaryFun E.law F →
      (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * F x y) →
      lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
          lqNorm 2 (fun x => ENNReal.ofReal (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K * T) ^ b) * M →
      ∀ z : Fin d → ℤ, (latticeSize z : ℝ) ≤ (2 * K * T) ^ b →
        ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
            E.mass x y * (v x y - areaMean (cellVolt (v x) 0)) ^ 2) ∂E.law ≤
          lossFactor K T c δ * (ENNReal.ofReal ((1 + latticeSize z) ^ 2 * U) * E.meanEnergy v +
            E.meanSq F + ENNReal.ofReal ((1 + latticeSize z) ^ 2 * T ^ (-q)) * M)

end HDHC
