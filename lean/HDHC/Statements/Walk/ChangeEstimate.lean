module

public import HDHC.Defs.Walk.Observation

/-!
# The change estimate
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (6.7), for both observations. The costs `d_{1,z}` depend on the first sample only and the
energies `e_{2,z}` on the second sample only. The right side is a sum in `[0, ∞]` over a
neighborhood of `O`; it may be infinite if `O` is infinite. Local weights enter through any
functions `h₁`, `h₂` that bound the weights within distance `k`. -/
def ChangeEstimate.Stmt : Prop :=
  ∀ (d k₂ : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
      (m₁ m₂ : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
      IsSpeedMass c₁ k₂ A₁ H₁ m₁ → IsSpeedMass c₁ k₂ A₂ H₂ m₂ →
      ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
      (O.Finite ∨ ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m₂ ≤ b * (1 + (latticeSize z : ℝ)) ^ q) →
      ∀ (t : ℝ) (p : Vec d) (B : Set (Fin d → ℤ)) (o : Observation d), 1 ≤ t → B.Finite →
        o.SupportedIn B → ∀ h₁ h₂ : (Fin d → ℤ) → ℝ,
        (∀ z, WeightBound H₁ k z (h₁ z) ∧ WeightBound H₂ k z (h₂ z)) →
        ENNReal.ofReal |o.value U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p) (affineCorr κ₀ t A₂ m₂ p) -
            o.value U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p)| ≤
          ENNReal.ofReal (c * √U) * ∑' z : latticeNbhd k O,
            ENNReal.ofReal (h₁ z ^ c * h₂ z ^ c *
              √((∑ z' ∈ latticeBox k z, o.cost κ₀ U t A₁ m₁ z') *
                ∑ z' ∈ latticeBox k z, localEnergy κ₀ t A₂ m₂ p z'))

end HDHC
