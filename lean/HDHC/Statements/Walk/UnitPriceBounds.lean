module

public import HDHC.Defs.Walk.Observation

/-!
# The price at a level

Part (c), several levels, is in the statements on the change of contrast.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.1): duality, the price of a solution, the energy as a lower bound, and the price of a
Lipschitz voltage with any current of total zero. -/
def UnitPriceBounds.Stmt : Prop :=
  ∀ (d : ℕ) (c₁ : ℝ), 1 ≤ d → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      (∀ v h v' h' : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal d n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ c * H ^ c * (b ^ 2 + currentNormSq h)

end HDHC
