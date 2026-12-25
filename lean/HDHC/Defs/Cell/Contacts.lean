module

public import HDHC.Defs.Cell.Boundary
public import HDHC.Defs.Foundation
public import HDHC.Defs.Network.Basic

/-!
# Contacts on the boundary of a box, the forward problem and the Robin map

A contact system on a box `O` is a finite partition of `∂O` into patches, each with a positive
conductance per unit area. Two instances occur:
* the unit cell with the squares of side `ε` and the conductance `ε⁻¹` (`Cube.contacts`);
* a patch `O_i` of Section 3, with the old squares on `∂O_i ∩ ∂Q` and new contacts of any positive
  conductance on the rest of `∂O_i` (`cutContacts` in `Defs/Cell/Patch.lean`).

The map of a contact system is a matrix `Λ`; for the unit cell it is a `CellMap d n` of
`Defs/Network/Basic.lean`. Forward extensions and Robin maps are predicates. That they exist and
are unique are the theorems `ForwardExtension.Stmt` and `RobinNetwork.Stmt`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

/-- The hypothesis on the coefficient in node R1: `𝐚` is measurable in `U`, and `𝐚` and `s⁻¹` are
essentially bounded there. The bounds are ellipticity constants, on which no estimate depends. -/
def IsEllipticOn (U : Set (Vec d)) (a : CoeffField d) : Prop :=
  (∀ i j, AEStronglyMeasurable (fun x => a x i j) (volume.restrict U)) ∧
    ∃ lam Lam : ℝ, ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix lam Lam (a x)

/-! ## Contact systems -/

/-- A family of patches of the boundary of a box, with a conductance per unit area for each. -/
structure ContactSystem (d : ℕ) (X : Type*) where
  patch : X → Set (Vec d)
  cond : X → ℝ

/-- The patches are disjoint and cover the boundary of `O` up to a null set; their areas and their
conductances are positive. -/
structure ContactSystem.IsValid {X : Type*} (𝒦 : ContactSystem d X) (O : Box d) : Prop where
  measurable : ∀ x, MeasurableSet (𝒦.patch x)
  area_pos : ∀ x, 0 < O.surface (𝒦.patch x)
  disjoint : Pairwise fun x y => Disjoint (𝒦.patch x) (𝒦.patch y)
  cover : O.surface (⋃ x, 𝒦.patch x)ᶜ = 0
  cond_pos : ∀ x, 0 < 𝒦.cond x

section Robin

variable {X : Type*} [Fintype X]

/-- `u ∈ H¹(O)`, with trace `g`, is the forward extension of the terminal voltage `f`: for every `v
∈ H¹(O)` with trace `h`, `∫_O ∇v · 𝐚 ∇u = Σ_x σ_x ∫_{patch x} h (f(x) - g)`. This is the equation
with the boundary term on the right side. -/
structure IsForwardExtension (O : Box d) (𝒦 : ContactSystem d X) (a : CoeffField d) (f : X → ℝ)
    (u : H1Function O.toSet) (g : Vec d → ℝ) : Prop where
  trace : IsTrace O u g
  weak : ∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O v h →
    ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (u.grad x)) =
      ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, h y * (f x - g y) ∂O.surface

/-- `Λ` is the Robin map of the contact system: every `f` has a forward extension `u` with `Λ f(x) =
σ_x ∫_{patch x} (f(x) - u)`. -/
def IsRobinMap (O : Box d) (𝒦 : ContactSystem d X) (a : CoeffField d) (Λ : Matrix X X ℝ) : Prop :=
  ∀ f : X → ℝ, ∃ (u : H1Function O.toSet) (g : Vec d → ℝ), IsForwardExtension O 𝒦 a f u g ∧
    ∀ x, (Λ *ᵥ f) x = 𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ∂O.surface

/-- The energy (2.3) of a pair `X = (∇u, j)` with its contacts, for the terminal voltage `f`, the
trace `g` of `u` and the normal trace `b` of `j`:
`∫_O |X|²_𝓜 + Σ_x (σ_x ∫_{patch x} |f(x) - g|² + σ_x⁻¹ ∫_{patch x} |b|²)`. -/
def contactEnergy (O : Box d) (𝒦 : ContactSystem d X) (a : CoeffField d)
    (P : Vec d → BlockVec d) (f : X → ℝ) (g b : Vec d → ℝ) : ℝ :=
  (∫ y in O.toSet, pairEnergy (a y) (P y)) +
    ∑ x, (𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ^ 2 ∂O.surface +
      (𝒦.cond x)⁻¹ * ∫ y in 𝒦.patch x, b y ^ 2 ∂O.surface)

end Robin

/-! ## The contacts of a cube -/

/-- The position in `ℝ^d` of a terminal of the cube `Q`. -/
def Cube.position (Q : Cube d) {n : ℕ} (x : Terminal d n) : Vec d :=
  Q.center + Q.side • x.point

/-- The open square of side `3^{-n} side Q` around a terminal, in its face. -/
def Cube.square (Q : Cube d) {n : ℕ} (x : Terminal d n) : Set (Vec d) :=
  {y | y x.dir = Q.position x x.dir ∧
    ∀ j ≠ x.dir, |y j - Q.position x j| < Q.side * mesh n / 2}

/-- The squares of side `3^{-n} side Q` on the faces of `Q`, all with conductance `σ`. -/
def Cube.contacts (Q : Cube d) (n : ℕ) (σ : ℝ) : ContactSystem d (Terminal d n) :=
  ⟨Q.square, fun _ => σ⟩

/-- `Λ` is the Robin map of the cell `C_z` at mesh `ε = 3^{-n}`, with conductance `ε⁻¹`. -/
def IsCellRobinMap (a : CoeffField d) (z : Fin d → ℤ) {n : ℕ} (Λ : CellMap d n) : Prop :=
  IsRobinMap (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a Λ

end

end HDHC
