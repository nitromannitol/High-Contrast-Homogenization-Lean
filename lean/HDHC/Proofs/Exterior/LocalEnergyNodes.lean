module

public import HDHC.Statements.Exterior.LocalEnergyNodes
import HDHC.Proofs.Exterior.LocalEnergyNodes.Tame
import HDHC.Proofs.Exterior.PlatePrice

/-!
# The local bound of the energy for the reduced networks

Node E40, `U < R`; Proposition E39, proof for `U < R`.

The density `J_y` is `ExtF.LocalEnergyNodes.density`: the entropy densities of two stopped problems
in `𝖡₆(y)` and, on the cells of `𝖡₁(y)`, the bound of the decay behind the collar. The network with
nodes of each cell is the map given by `HasNodes`. `ExtF.LocalEnergyNodes.exists_hasLocalEnergy`
gives the bound once the sum of `J_y` over `𝖡₁(y)` is tame, which is
`ExtF.LocalEnergyNodes.exists_profile_density` with the price of a plate.
-/

@[expose] public section

namespace HDHC

open ExtF.LocalEnergyNodes in
/-- E40 for the levels with a network with nodes. -/
theorem LocalEnergyNodes.proof : LocalEnergyNodes.Stmt := by
  intro q hq
  obtain ⟨C, C₁, hC, hC₁, hlocal⟩ := exists_hasLocalEnergy q hq
  obtain ⟨prof, C₂, hC₂, htame⟩ := exists_profile_density PlatePrice.proof q hq C hC
  refine ⟨prof, C₁ + C₂, add_nonneg hC₁ hC₂, fun n S _ _ D h hlarge ⟨N, T, _, hTm, hT⟩ => ?_⟩
  have h2K : 1 ≤ 2 * D.K := by linarith only [h.one_lt]
  have hpow : ∀ C', C' ≤ C₁ + C₂ → (2 * D.K) ^ C' ≤ D.F.U := fun C' hC' =>
    (Real.rpow_le_rpow_of_exponent_le h2K hC').trans hlarge
  exact hlocal prof n S D h (hpow C₁ (le_add_of_nonneg_right hC₂)) N T hTm hT
    (htame n S D h (hpow C₂ (le_add_of_nonneg_left hC₁)) N T hTm hT)

end HDHC
