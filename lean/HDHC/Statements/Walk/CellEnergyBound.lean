module

public import HDHC.Defs.Walk.Space

/-!
# The energy of one cell
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.8): `E_{C_z}(v) ≤ ½ ‖v‖²_m + Σ_x h(x)² v(x) 𝖠v(x)` for an arbitrary voltage `v` and the plate
`h` of the transposed field; the norm is over the cells at distance at most `101 d`. No constants.
The last sum is at most zero if `(𝖠 + μ m) v = 0` where `h ≠ 0`, for some `μ ≥ 0`; this is the
second part. -/
def CellEnergyBound.Stmt : Prop :=
  ∀ (d n k : ℕ) (U κ₀ c₁ c₂ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
    (m : Contact d n → ℝ), 1 ≤ d → IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m →
    ∀ (z : Fin d → ℤ) (h : Contact d n → ℝ), IsPlate (globalNet fun z' => (A z')ᵀ) z h →
      ∀ v : Contact d n → ℝ,
        cellE A z v ≤ 1 / 2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' (fun x => m x * v x ^ 2) +
          ∑' x, h x ^ 2 * v x * (globalNet A).op v x ∧
        ∀ μ : ℝ, 0 ≤ μ → (∀ x, h x ≠ 0 → (globalNet A).op v x + μ * m x * v x = 0) →
          cellE A z v ≤ 1 / 2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' fun x => m x * v x ^ 2

end HDHC
