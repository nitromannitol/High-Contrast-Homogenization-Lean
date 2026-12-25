module

public import HDHC.Defs.Walk.Observation

/-!
# The price of an observation after a correction
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (6.3), with the constant 6. The data `l_C` are arbitrary functions and `k_C` arbitrary currents
of total zero on the cells; `(y, j)` is a pair on the whole graph. All of them have finite support.
The correction may be any function of the sample. -/
def CorrectionPrice.Stmt : Prop :=
  ∀ (d n k : ℕ) (U κ₀ c₁ c₂ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
    (m : Contact d n → ℝ), 1 ≤ d → 1 ≤ t → IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m →
    ∀ l kc j : (Fin d → ℤ) → Terminal d n → ℝ, l.support.Finite → kc.support.Finite →
      j.support.Finite → (∀ z, IsZeroTotal (kc z)) → IsCurrentField j →
      ∀ y : Contact d n → ℝ, y.support.Finite →
        let g := glueSum fun z => (A z)ᵀ *ᵥ l z + (√U)⁻¹ • kc z
        let w := fun x => t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => g y / m y) x
        ∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z - l z)) +
            ENNReal.ofReal t⁻¹ * massNormSq m w ≤
          6 * (∑' z, ENNReal.ofReal (unitPrice U (A z) (l z + cellVolt y z) (kc z + j z)) +
            ENNReal.ofReal t⁻¹ * massNormSq m y)

end HDHC
