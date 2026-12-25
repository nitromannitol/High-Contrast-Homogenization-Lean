module

public import HDHC.Defs.Cell.RefinedNodes
public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Exterior.Class
public import HDHC.Defs.FoundationMaps

/-!
# The class of levels and the mass of Proposition 9.1

Setup of Part C; setup of Section 10.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

/-! ## The class `𝔑₄` -/

/-- The network of almost every cell is `Elim(𝒯) / √U`, where `𝒯` is one measurable function of the
data of the cell, with nodes of a deterministic depth `N ≥ k(√U)`, and has the bound (4.4) with the
constant `c H^c`. The mesh is at most the side of the smallest cube of a node. -/
def HasNodes {d n : ℕ} {S : Type} [MeasurableSpace S] (b : ℕ) (c : ℝ) (V : CellEnv d S)
    (F : Level d n S) : Prop :=
  ∃ (N : ℕ) (T : S → RefinedMap d n b N), b * N ≤ n ∧
    (∀ i j, Measurable fun s => T s i j) ∧
    ∀ᵐ x ∂V.law, ∀ z, IsNodeNetwork (√F.U) (c * V.weight (x z) ^ c) (T (x z)) (F.net (x z))

/-- The network of every cell is the Robin map of a coefficient with the bound (2.1) at the level
`U`. The law of the array is the image of a law `Q` of coefficients, as in `IsSurfaceLevel`; the
cell `z` has the data of the coefficient `a(· + z)`, and the properties hold for `Q`-almost every
coefficient and all cells. So no measurable choice of a coefficient from the data is needed. The
matrices of the means of the forward extension over the triadic descendants of side `3⁻¹, …, 3⁻ⁿ`,
for the coefficient and for its transpose, are measurable functions of the data. -/
def HasRobinMeans {d n : ℕ} {S : Type} [MeasurableSpace S] (γ : ℝ) (V : CellEnv d S)
    (F : Level d n S) : Prop :=
  ∃ (Q : Measure (CoeffSpace d)) (data : CoeffSpace d → S)
    (Mm MmT : S → Matrix (InnerNode d 1 n) (Terminal d n) ℝ),
    (Measurable fun a (z : Fin d → ℤ) => data (translateCoeff z a)) ∧
    V.law = Q.map (fun a z => data (translateCoeff z a)) ∧
    (∀ i j, Measurable fun s => Mm s i j) ∧ (∀ i j, Measurable fun s => MmT s i j) ∧
    ∀ᵐ a ∂Q, ∀ z : Fin d → ℤ,
      let a' := translateCoeff z a
      HasDescendantBound γ (√F.U) (V.weight (data a')) (unitCell 0) a' ∧
      IsCellRobinMap a'.field 0 (F.net (data a')) ∧ IsInnerMean a'.field (Mm (data a')) ∧
      IsInnerMean (transposeCoeff a').field (MmT (data a'))

/-- The class `𝔑₄` of Proposition 9.1: `U < R` and the network comes from a network with nodes, or
`U = R` and it is the Robin map. The number `R` occurs in the second case only, as `R = U`. -/
def LevelClass.nodal (d : ℕ) (γ : ℝ) (b : ℕ) (c : ℝ) : LevelClass d := fun _ _ _ V _ F =>
  HasNodes b c V F ∨ HasRobinMeans γ V F

/-- The levels of `𝔑₄` with `m_U^{(2)} < U^κ`, E24c. -/
def LevelClass.thin (d : ℕ) (γ : ℝ) (b : ℕ) (c : ℝ) : LevelClass d := fun n S _ V K F =>
  LevelClass.nodal d γ b c n S V K F ∧ ¬LevelClass.wide d n S V K F

/-! ## The mass with all assignments `{𝖠_C, D_C}` -/

/-- An assignment: for each cell of a plate, relative to its center, the choice between the actual
map (`false`) and the second map (`true`). -/
abbrev PlateAssignment (d : ℕ) := latticeBox (100 * d + 1) (0 : Fin d → ℤ) → Bool

/-- The number of assignments. -/
def assignmentCount (d : ℕ) : ℕ := Fintype.card (PlateAssignment d)

/-- The field of an assignment for the plate with center `z`. Off the cells of the plate it is the
actual map; the plate does not depend on these cells. -/
def assignedMap {d n : ℕ} (A D : (Fin d → ℤ) → CellMap d n) (α : PlateAssignment d)
    (z z' : Fin d → ℤ) : CellMap d n :=
  if h : z' - z ∈ latticeBox (100 * d + 1) (0 : Fin d → ℤ) then
    if α ⟨z' - z, h⟩ then D z' else A z'
  else A z'

/-- The assignment without the second map is the actual field; so one of the assignments is the
actual map on the cells of the plate, as `MassData.IsPlateMass` asks. -/
theorem assignedMap_false {d n : ℕ} (A D : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ) :
    assignedMap A D (fun _ => false) z = A := by
  funext z'
  simp [assignedMap]

/-- `m` is the mass (5.4) with `m⁰ = 0` and all assignments `{𝖠_C, D_C}` on the cells of a plate.
The plates are unique, so this determines `m`. -/
def IsPairMass {d n : ℕ} (A D : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) : Prop :=
  ∃ M : MassData d n (assignmentCount d),
    (∀ α z, M.map α z = assignedMap A D ((Fintype.equivFin (PlateAssignment d)).symm α) z) ∧
    (∀ α z, IsPlate (globalNet (M.map α z)) z (M.plate α z)) ∧
    (∀ α z, IsPlate (globalNet fun z' => (M.map α z z')ᵀ) z (M.plateT α z)) ∧
    M.base = 0 ∧ m = M.mass

/-- The level `F` with the mass of Proposition 9.1: `G` is a reduction of `F` at the level one, with
its own class constant `c₁`, `D_C = Λ_1 / √U`, (5.3), and the mass is that of `IsPairMass` in almost
every sample. -/
structure IsPairLevel {d n : ℕ} {S : Type} [MeasurableSpace S] (𝔟 : CompactBase) (s : WalkConst)
    (K c c₁ : ℝ) (V : CellEnv d S) (F G : Level d n S) (m : Sample d S → Contact d n → ℝ)
    (κ₀ : ℝ) : Prop where
  massLevel : IsMassLevel 𝔟 s K c V F m κ₀
  level_one : IsLevel V c₁ G
  one : G.U = 1
  reduction : IsReduction V 𝔟.compare G F
  pairMass : ∀ᵐ x ∂V.law, IsPairMass (F.field x) (fun z => (√F.U)⁻¹ • G.net (x z)) (m x)

end

end HDHC
