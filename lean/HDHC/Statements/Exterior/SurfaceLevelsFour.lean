module

public import HDHC.Defs.Exterior.NodalClass
public import HDHC.Defs.Exterior.SurfaceLevel

/-!
# The levels of a law for d = 4

The case `d = 4`.
-/

@[expose] public section

namespace HDHC

/-- For `d = 4` every law with (P1)-(P3) and every `V ≤ R = 4Π` give a level `Λ_V`, with direct
reductions at all powers of two below `V`, and all of them are in the class `𝔑₄`. The mesh is fine:
`n ≥ b k(√R)`. The data of a cell are the Robin map, the weight `H_C`, the maps and the networks
with nodes of `CellNetworks` for the finite list `2^i < V`, and the matrices of
`InnerMeanMeasurable` for the coefficient and its transpose. The constant `𝔟.compare` is the maximum
of 2000 and the constant `κ` of `CellNetworks`. -/
def SurfaceLevelsFour.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ (𝔟 : CompactBase) (a₀ b : ℕ) (c₄ c : ℝ), 2000 ≤ 𝔟.compare ∧
    IsNodeScales 4 γ a₀ b ∧ 1 ≤ c₄ ∧ 1 ≤ c ∧
    HasSurfaceFamily 4 γ 𝔟 (LevelClass.nodal 4 γ b c₄) c

end HDHC
