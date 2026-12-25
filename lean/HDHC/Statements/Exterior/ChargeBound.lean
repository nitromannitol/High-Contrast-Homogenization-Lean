module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The solution at the zero plate
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E37, for one network field at any level and any speed mass. The square of a solution,
integrated against the charge on the zero plate, is at most `Poly` times its energy in a
neighborhood `B` of the plates. Inputs: `SquareIdentity`, the product bound (4.2). `μ⁻¹ = t ≤ U³`
in all uses; it enters through `‖w‖²_m ≤ t H(w, B)`. -/
def ChargeBound.Stmt : Prop :=
  ∀ (c₁ : ℝ) (k₂ : ℕ), 1 ≤ c₁ → ∃ (C : ℝ) (ρ : ℕ), 0 ≤ C ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin 4 → ℤ) → CellMap 4 n) (H : (Fin 4 → ℤ) → ℝ)
      (m : Contact 4 n → ℝ), IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₁ k₂ A H m →
    ∀ B₁ B₂ B : Set (Fin 4 → ℤ), B.Finite → latticeNbhd ρ B₁ ⊆ B₂ → latticeNbhd ρ B₂ ⊆ B →
    ∀ (h μ : ℝ), (∀ z ∈ B, H z ≤ h) → 0 < μ → μ ≤ 1 → μ⁻¹ ≤ U ^ 3 →
    ∀ 𝔥 : Contact 4 n → ℝ, IsEquilibrium A B₁ B₂ 𝔥 →
    ∀ w : Contact 4 n → ℝ, SolvesOn A m μ w (innerContacts n B) →
      ∑' x, outerCharge A 𝔥 x * w x ^ 2 ≤ C * (U * h) ^ C * regionEnergy A m μ w B

end HDHC
