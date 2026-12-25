module

public import HDHC.Defs.Walk.Observation

/-!
# The exact difference of an observation between two samples
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (6.10). The set `O` is finite, or arbitrary if the masses `m₂(P_z)` grow at most polynomially.
All sums converge absolutely; this is part of the claim. The datum `l_C` is extended to the whole
graph as the affine function `a_C · (x - z_C)`. -/
def ObservationDifference.Stmt : Prop :=
  ∀ (d n k₂ : ℕ) (U κ₀ c₁ t : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
    (m₁ m₂ : Contact d n → ℝ), 1 ≤ d → 1 ≤ t →
    IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
    IsSpeedMass c₁ k₂ A₁ H₁ m₁ → IsSpeedMass c₁ k₂ A₂ H₂ m₂ →
    ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
      (O.Finite ∨ ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m₂ ≤ b * (1 + (latticeSize z : ℝ)) ^ q) →
      ∀ (p : Vec d) (B : Set (Fin d → ℤ)), B.Finite →
        let u₁ := affineVolt κ₀ t A₁ m₁ p
        let u₂ := affineVolt κ₀ t A₂ m₂ p
        let φ₁ := affineCorr κ₀ t A₁ m₁ p
        let φ₂ := affineCorr κ₀ t A₂ m₂ p
        (∀ a c : (Fin d → ℤ) → Vec d, (Observation.flux a c).SupportedIn B →
          let w := (Observation.flux a c).adjoint κ₀ U t A₁ m₁
          let S₁ := fun z => transferCell O A₁ A₂ z u₂ fun x =>
            w x - vecDot (a z) (x.point - intVec z)
          let S₂ := fun z => transferMass O m₁ m₂ z φ₂ w
          Summable S₁ ∧ Summable S₂ ∧
          (Observation.flux a c).value U A₂ m₂ u₂ φ₂ - (Observation.flux a c).value U A₁ m₁ u₁ φ₁ =
            ∑' z, S₁ z + t⁻¹ * ∑' z, S₂ z +
              (√U)⁻¹ * ∑' z, flatCurrent (c z) ⬝ᵥ cellVolt (fun x => u₂ x - transfer O u₂ x) z) ∧
        ∀ r : (Fin d → ℤ) → ℝ, (Observation.mass r).SupportedIn B →
          let w := (Observation.mass r).adjoint κ₀ U t A₁ m₁
          let S₁ := fun z => transferCell O A₁ A₂ z u₂ w
          let S₂ := fun z => transferMass O m₁ m₂ z φ₂ w
          Summable S₁ ∧ Summable S₂ ∧
          (Observation.mass r).value U A₂ m₂ u₂ φ₂ - (Observation.mass r).value U A₁ m₁ u₁ φ₁ =
            ∑' z, S₁ z + t⁻¹ * ∑' z, S₂ z +
              ((∑' z, r z * faceSum z fun x => m₂ x * φ₂ x) -
                ∑' z, r z * faceSum z fun x => m₁ x * transfer O φ₂ x)

end HDHC
