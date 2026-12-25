module

public import HDHC.Defs.Walk.Space

/-!
# A plate mass is a speed mass
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.4): a plate mass is a speed mass, for the field and for the transposed field. The maps in the
list need not be companions of the actual ones. -/
def PlateMassSpeed.Stmt : Prop :=
  ∀ (d N : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n N, D.IsPlateMass c₁ A H →
        IsSpeedMass c (210 * d) A H D.mass ∧
        IsSpeedMass c (210 * d) (fun z => (A z)ᵀ) H D.mass ∧
        ∀ z, (d : ℝ) ≤ faceSum z D.mass

end HDHC
