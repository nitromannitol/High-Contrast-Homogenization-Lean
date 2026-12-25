module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Walk.Variance

/-!
# Observations at a lower level: finite time and remainder
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C18.2. In the first two parts the test load `b₁` has price at most one at the lower level, with
`K_Z` replaced by `-K_Z` for the reversed walk, `σ = -1`; the two components of `R_{n,Z}` in a
direction `ν` are the cases `(0, A_Z ν)` and `√Z (A_Z⁻¹ ν, K_Z A_Z⁻¹ ν)`. The first part does not
use DEC. In the second there is no relation between `t` and `r`. The third is (2c) for `R_{n,Z}`. -/
def LowerLevelFields.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (N : ℕ) (A M δ : ℝ), 0 ≤ A → 0 ≤ M → 0 < δ →
      ∀ (a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsChainBelow V 𝔟.compare c N F W →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → r ≤ (2 * K * F.U) ^ M →
        IsKernel (m₀ + d + 2) χ →
        let ψ := sampleWeight χ (r • W.A) y
        let vol := (r • W.A).det
        let 𝓦 : ℝ → WalkEnv d n S := fun σ =>
          if σ = 1 then F.walkEnv V m κ₀ else (F.walkEnv V m κ₀).transpose
        let late : ℝ → Prop := fun t => F.U ≤ t ∧ t ≤ (2 * K * F.U) ^ M ∧
          (2 * K) ^ (-A) * (F.U * max (F.radius β e E K) r ^ 2) ≤ t
        (∀ σ ∈ ({1, -1} : Set ℝ), ∀ b₁ : BlockVec d, W.form (b₁.1, σ • b₁.2) ≤ 1 →
          ∀ p u, (𝓦 σ).IsSolution F.U p u → ∀ t : ℝ, late t →
            ProbabilityTheory.evariance ((𝓦 σ).observe F.U p t (testFlux ψ b₁)) V.law ≤
              lossFactor K F.U C δ * ENNReal.ofReal (√F.U * t / vol) *
                ((𝓦 σ).slopeEnergy p t * (𝓦 σ).meanEnergy u) ^ (1 / 2 : ℝ)) ∧
        ∀ T₀ : ℝ, 1 ≤ T₀ → HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
          (∀ σ ∈ ({1, -1} : Set ℝ), ∀ b₁ : BlockVec d, W.form (b₁.1, σ • b₁.2) ≤ 1 →
            ∀ p u, (𝓦 σ).IsSolution F.U p u → ∀ j : ℕ,
              let t := dyadicTime T₀ j
              (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t → t ≤ (2 * K * F.U) ^ M →
              ∫⁻ x, ENNReal.ofReal (Observation.fluxValue F.U ((𝓦 σ).field x)
                  (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2)
                  (fun y' => u x y' - (𝓦 σ).volt p t x y') ^ 2) ∂V.law ≤
                lossFactor K F.U C δ * ENNReal.ofReal ((T₀ / t) ^ a) * (𝓦 σ).meanEnergy u) ∧
          ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ j : ℕ,
            let t := dyadicTime T₀ j
            late t → sampleVariance V F W b u₁ u₂ r χ y ≤
              lossFactor K F.U C δ * ENNReal.ofReal (√F.U * t / vol + (T₀ / t) ^ a)

end HDHC
