module

public import HDHC.Defs.Cell.Contacts
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Boundary patches of a cell

The side `r` is `mesh k = 3^{-k}`, and `ε = mesh n` with `k ≤ n`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

/-- The box `O` is a union of at most `N` triadic descendants of `Q` of side `r` (closed cubes). -/
def IsCellUnion (Q : Cube d) (r : ℝ) (N : ℕ) (O : Box d) : Prop :=
  ∃ s : Finset (Cube d), s.card ≤ N ∧ (∀ R ∈ s, IsTriadicDescendant Q R ∧ R.side = r) ∧
    O.closedSet = ⋃ R ∈ s, R.toBox.closedSet

/-- The regularity of one function of a family at side `r`: `ψ` is continuous on the closed cell; on
every closed descendant of side `r` it is the restriction of a `C²` function on `ℝ^d` with `|∇^k ψ|
≤ κ r^{-k}`, `k = 0, 1, 2`, there. The norms of the derivatives are those for the maximum norm on
`ℝ^d`; they are at least the Euclidean ones. -/
structure IsPatchFunction (Q : Cube d) (κ r : ℝ) (ψ : Vec d → ℝ) : Prop where
  continuousOn : ContinuousOn ψ Q.toBox.closedSet
  smooth : ∀ R : Cube d, IsTriadicDescendant Q R → R.side = r →
    ∃ φ : Vec d → ℝ, ContDiff ℝ 2 φ ∧ ∀ x ∈ R.toBox.closedSet, ψ x = φ x ∧
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k φ x‖ ≤ κ / r ^ k

/-- A `(κ, N)`-family at side `r`, node D3.1: finitely many functions, each zero off the ball
`B(y_i, κ r)`, `y_i ∈ ∂Q`; every point is in at most `N` of the balls `B(y_i, 10 d κ r)`. -/
structure IsPatchFamily (Q : Cube d) (κ : ℝ) (N : ℕ) (r : ℝ) {ι : Type*} [Fintype ι]
    (ψ : ι → Vec d → ℝ) (y : ι → Vec d) : Prop where
  regular : ∀ i, IsPatchFunction Q κ r (ψ i)
  center_mem : ∀ i, y i ∈ Q.toBox.boundary
  eq_zero : ∀ i, ∀ x ∈ Q.toBox.closedSet, κ * r ≤ eucDist x (y i) → ψ i x = 0
  overlap : ∀ x, {i | eucDist x (y i) < 10 * d * κ * r}.ncard ≤ N

/-- Boxes `O_i` in `Q` that enclose the supports of a family: each is a union of at most `N'`
descendants of side `r`; `ψ_i` vanishes off `O_i` and on the part `Γ_i = ∂O_i ∖ ∂Q` of its boundary;
every point is in at most `N` of the boxes. -/
structure IsPatchCover (Q : Cube d) (N N' : ℕ) (r : ℝ) {ι : Type*} [Fintype ι]
    (ψ : ι → Vec d → ℝ) (O : ι → Box d) : Prop where
  nondegenerate : ∀ i, (O i).IsNondegenerate
  isCellUnion : ∀ i, IsCellUnion Q r N' (O i)
  eq_zero : ∀ i, ∀ x ∈ Q.toBox.closedSet,
    x ∉ (O i).closedSet ∨ x ∈ (O i).boundary \ Q.toBox.boundary → ψ i x = 0
  overlap : ∀ x, {i | x ∈ (O i).closedSet}.ncard ≤ N

open scoped Classical in
/-- The terminals of `Q` on the part `Σ = ∂O ∩ ∂Q` of the boundary of the patch `O`. -/
def cutTerminals (Q : Cube d) (n : ℕ) (O : Box d) : Finset (Terminal d n) :=
  {x | Q.square x ⊆ O.boundary}

/-- The old contacts of the patch: the squares on `Σ` with conductance `ε⁻¹`. In general they do not
cover `∂O`; they are used for the energy of a pair with its contacts on `Σ`. -/
def oldContacts (Q : Cube d) (n : ℕ) (O : Box d) : ContactSystem d (cutTerminals Q n O) :=
  ⟨fun x => Q.square x.1, fun _ => (mesh n)⁻¹⟩

/-- The contacts of the cut patch: the old squares on `Σ` with conductance `ε⁻¹` and new contacts
`P` on `Γ = ∂O ∖ ∂Q` with the conductances `τ`. -/
def cutContacts (Q : Cube d) (n : ℕ) (O : Box d) {J : Type*} (P : J → Set (Vec d)) (τ : J → ℝ) :
    ContactSystem d (cutTerminals Q n O ⊕ J) :=
  ⟨Sum.elim (oldContacts Q n O).patch P, Sum.elim (oldContacts Q n O).cond τ⟩

/-- The voltage `y = ψ v` on the old terminals of a patch, zero on the new ones. -/
def cutVoltage (Q : Cube d) (n : ℕ) (O : Box d) (J : Type*) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (ψ : Vec d → ℝ) (v : Terminal d n → V) :
    cutTerminals Q n O ⊕ J → V :=
  Sum.elim (fun x => ψ (Q.position x.1) • v x.1) fun _ => 0

end

end HDHC
