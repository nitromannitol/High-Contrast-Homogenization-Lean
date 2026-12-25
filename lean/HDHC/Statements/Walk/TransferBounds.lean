module

public import HDHC.Defs.Walk.Observation

/-!
# Transfer between two samples
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (6.9): the two samples have the same `U`, mesh and orientation; `O`, finite or infinite,
contains all changes of the maps and of the masses. The number `h` is a bound for both weights near
`z`. -/
def TransferBounds.Stmt : Prop :=
  ∀ (d k₂ : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
      (m₁ m₂ : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
      IsSpeedMass c₁ k₂ A₁ H₁ m₁ → IsSpeedMass c₁ k₂ A₂ H₂ m₂ →
      ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
      ∀ (u v : Contact d n → ℝ) (z : Fin d → ℤ),
        (∀ h : ℝ, WeightBound H₁ k z h → WeightBound H₂ k z h →
          |transferCell O A₁ A₂ z u v| ≤ c * h ^ c *
            √(U * (∑ z' ∈ latticeBox 2 z, cellE A₂ z' u) * ∑ z' ∈ latticeBox 2 z, cellE A₁ z' v) ∧
          |transferMass O m₁ m₂ z u v| ≤ c * h ^ c *
            √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * u x ^ 2) *
            √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * v x ^ 2)) ∧
        (z ∉ latticeNbhd 1 O → transferCell O A₁ A₂ z u v = 0 ∧ transferMass O m₁ m₂ z u v = 0)

end HDHC
