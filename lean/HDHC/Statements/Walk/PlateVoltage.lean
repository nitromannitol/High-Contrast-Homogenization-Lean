module

public import HDHC.Defs.Walk.Space

/-!
# Plates
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.2): for a field of plate maps the plate voltage exists and is unique; it has values in `[0,
1]`; `h L h ≥ 0` and `(h - 1) L h ≥ 0` everywhere; its energy is bounded by a power of the weights
near the plate; and it depends only on the maps of the cells near the plate. The transposed field is
covered, since plate maps are stable under transposition. -/
def PlateVoltage.Stmt : Prop :=
  ∀ (d : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (B : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ), (∀ z, 1 ≤ H z) →
      (∀ z, IsPlateMap (c₁ * H z ^ c₁) (B z)) → ∀ z : Fin d → ℤ,
        ∃ h : Contact d n → ℝ, IsPlate (globalNet B) z h ∧
          (∀ g, IsPlate (globalNet B) z g → g = h) ∧
          (∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ h x * (globalNet B).op h x ∧
            0 ≤ (h x - 1) * (globalNet B).op h x) ∧
          (∀ w, WeightBound H (100 * d + 1) z w →
            (globalNet B).energySum h ≤ ENNReal.ofReal (c * w ^ c)) ∧
          ∀ B' : (Fin d → ℤ) → CellMap d n, (∀ z', IsNetwork (B' z')) →
            (∀ z' ∈ latticeBox (100 * d + 1) z, B' z' = B z') → IsPlate (globalNet B') z h

end HDHC
