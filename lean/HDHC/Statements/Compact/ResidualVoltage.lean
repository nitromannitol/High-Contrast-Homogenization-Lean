module

public import HDHC.Defs.Compact.Cutoff

/-!
# The residual voltage
-/

@[expose] public section


namespace HDHC

/-- C11c, for the two closings. The numbers `s₁`, `s₂` bound `∇PΦ` and its Lipschitz constant on the
closed cell; `∇PΦ = PF` by `MeanPotential`. -/
def ResidualVoltage.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m : ℕ) (X : CutData d n m), X.IsAdmissible →
    ∀ (w Θ : ℝ) (z : Fin d → ℤ), 0 < w → 0 ≤ Θ → IsSmoothAt w Θ X.θ →
      (∀ c₀ : ℝ,
        HasLipBound (X.residualConst c₀ z) (c * Θ * |X.Φ (intVec z) - c₀| / w ^ 2)) ∧
      ∀ s₁ s₂ : ℝ,
        (∀ y ∈ closedCell d, √(vecNormSq (vecGrad X.meanPot (intVec z + y))) ≤ s₁) →
        (∀ y ∈ closedCell d, ∀ y' ∈ closedCell d, eucDist (vecGrad X.meanPot (intVec z + y))
          (vecGrad X.meanPot (intVec z + y')) ≤ s₂ * eucDist y y') → 0 ≤ s₂ →
        HasLipBound (X.residualMean z)
          (c * Θ * (|X.Φ (intVec z) - X.meanPot (intVec z)| / w ^ 2 + s₁ / w + s₂))

end HDHC
