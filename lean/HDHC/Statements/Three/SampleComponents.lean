module

public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Compact.SampleVariance
public import HDHC.Defs.Three.Tests

/-!
# The second moment of cell samples and the variances of tests

Needed for AC18f and AC20d.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C18. The pair `X_U` is the sum of two solutions `u₊`, `u₋`, one for each
orientation, with `𝒟(u₊) + 𝒟(u₋) = 1/2` for `𝒢_U(b) = 1`. In a direction `ν` the two components of
the vector in `R_{r,Z}` are `𝓕(u₊) ± 𝓕(u₋)` minus the mean, where `𝓕` is the observation of the
load `(0, A_Z ν)` or `√Z (A_Z⁻¹ ν, K_Z A_Z⁻¹ ν)`, both with `𝒢_Z = 1`. So a bound `X 𝒟(u)` for the
variance of all these observations of a solution `u` gives the bound `C X` for `R_{r,Z}`; `C`
depends on `d` only. Inputs: the means of `g_C` and `j_C` for a solution, as in
`StationaryCancellation`, and `IsMeanMatrix`. -/
def SampleComponents.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (𝔟 : CompactBase) (s : WalkConst) (c : ℝ) (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K →
    ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d) (X : ℝ≥0∞), 0 < r → IsKernel 0 χ →
        let ψ := sampleWeight χ (r • W.A) y
        (∀ (side : Bool) (b₁ : BlockVec d), W.sideForm side b₁ ≤ 1 →
          ∀ p u, (F.sideEnv V m κ₀ side).IsSolution F.U p u →
            evariance (fun x => Observation.fluxValue F.U ((F.sideEnv V m κ₀ side).field x)
              (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2) (u x)) V.law ≤
                X * (F.sideEnv V m κ₀ side).meanEnergy u) →
        sampleVariance V F W b u₁ u₂ r χ y ≤ ENNReal.ofReal C * X

end HDHC
