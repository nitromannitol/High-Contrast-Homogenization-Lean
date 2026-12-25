module

public import HDHC.Defs.Compact.Cutoff

/-!
# Potential for a difference of means
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- C9. `P` is the identity or `P_L`, and `P' = P_{L'}`. The field `J` is smooth and `div J = 0` in
the sense of distributions, as `FieldIdentities` gives it; in all uses this is the case. The first
two clauses are the identity `P - P' = (I - P') P - (I - P) P'` and `∇ P_L Φ = P_L ∇Φ`. The bounds
are for any positive definite `A`, with integrals in `[0, ∞]`. -/
def MeanPotential.Stmt : Prop :=
  ∀ (d : ℕ) (χ : Vec d → ℝ), 2 ≤ d → IsBump χ →
    (∀ L L' : Mat d, L.PosDef → L'.PosDef → ∀ g : Vec d → ℝ, LocallyIntegrable g → ∀ x,
      kernelMean χ L g x - kernelMean χ L' g x =
        meanDiff χ (some L) L' g x - meanDiff χ (some L') L g x) ∧
    (∀ L : Mat d, L.PosDef → ∀ Φ : Vec d → ℝ, LocallyLipschitz Φ →
      ContDiff ℝ ∞ (kernelMean χ L Φ) ∧
      ∀ x, vecGrad (kernelMean χ L Φ) x = kernelMean χ L (vecGrad Φ) x) ∧
    ∀ (o : Option (Mat d)) (L' K' : Mat d) (θ Φ : Vec d → ℝ) (J : Vec d → Vec d),
      (∀ L, o = some L → L.PosDef) → L'.PosDef → IsSkewMat K' → (o = none → K' = 0) →
      ContDiff ℝ ∞ θ → HasCompactSupport θ → LocallyLipschitz Φ → ContDiff ℝ ∞ J →
      (∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ y, fderiv ℝ g y (J y) = 0) →
      let D := driftField χ o K' (vecGrad Φ) J
      let σ := skewPotential χ L' D
      let B := cutField χ o L' K' θ Φ (vecGrad Φ) J
      ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ B ∧ (∀ x, IsSkewMat (σ x)) ∧ (∀ x, divergence D x = 0) ∧
      (∀ x i, divergence (fun y => σ y i) x = D x i - kernelMean χ L' D x i) ∧
      (∀ x, divergence B x = -vecDot (vecGrad θ x) (meanDiff χ o L' J x)) ∧
      ∀ (A : Mat d) (x : Vec d), A.PosDef →
        let κ : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (L'.det⁻¹ * χ (L'⁻¹ *ᵥ y))
        ENNReal.ofReal |meanDiff χ o L' Φ x| ≤ ∫⁻ y, κ y * ∫⁻ s in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal |vecDot (A⁻¹ *ᵥ y) (A *ᵥ optMean χ o (vecGrad Φ) (x - s • y))| ∧
        ENNReal.ofReal (opNorm (A⁻¹ * σ x * A⁻¹)) ≤
          2 * ∫⁻ y, κ y * ∫⁻ s in Set.Icc (0 : ℝ) 1, ENNReal.ofReal
            (√(vecNormSq (A⁻¹ *ᵥ y)) * √(vecNormSq (A⁻¹ *ᵥ D (x - s • y))))

end HDHC
