module

public import HDHC.Defs.Walk.Space

/-!
# The joined network of all cells

This is the bridge from cell maps to the abstract statements on `RateNetwork` and `KilledWalk`. -/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- For a field of networks on the cells: the joined network is regular; its transpose is the joined
network of the transposed maps; the operator is the sum of the cell maps; the energy of a label is
the energy of the cell; the sum of `Γ(v)` is the energy; a jump in the cell `z` connects terminals
whose first cells are `z` or neighbors of `z`. For a network field and a mass `m ≥ ω` the walk with
the clock rate `2 κ₀` is admissible. Only constants have zero energy. -/
def GlobalNetwork.Stmt : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → ∀ A : (Fin d → ℤ) → CellMap d n, (∀ z, IsNetwork (A z)) →
    (globalNet A).IsRegular ∧
    (globalNet A).transpose = globalNet (fun z => (A z)ᵀ) ∧
    (∀ (v : Contact d n → ℝ) x, (globalNet A).op v x = glueSum (fun z => A z *ᵥ cellVolt v z) x) ∧
    (∀ (v : Contact d n → ℝ) z, (globalNet A).cellEnergy z v = ENNReal.ofReal (cellE A z v)) ∧
    (∀ v : Contact d n → ℝ,
      ∑' x, ENNReal.ofReal ((globalNet A).gamma v x) = (globalNet A).energySum v) ∧
    (∀ z x y, (globalNet A).rate z x y ≠ 0 → x.1 ∈ latticeBox 1 z ∧ y.1 ∈ latticeBox 1 z) ∧
    (∀ (U c κ₀ t : ℝ) (H : (Fin d → ℤ) → ℝ) (m : Contact d n → ℝ), IsNetworkField U c κ₀ A H →
      0 < t → (∀ x, contactArea d n ≤ m x) →
        (fieldWalk κ₀ A m t).IsAdmissible ∧
          ∀ v : Contact d n → ℝ, (globalNet A).energySum v = 0 → ∀ x y, v x = v y)

end HDHC
