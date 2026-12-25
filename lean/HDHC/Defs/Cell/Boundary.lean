module

public import HDHC.Defs.Response
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Boxes, their surface measure, traces and normal traces

Ruling:

* The surface measure of a box is the sum over its `2 d` faces of the `(d-1)`-dimensional Lebesgue
  measure. It is a measure on `ℝ^d`, so functions on the boundary are functions on `ℝ^d`,
  identified when they agree almost everywhere for this measure.
* The trace of `u ∈ H¹` and the normal trace of a field `j` are predicates, given by Green's
  formula with smooth tests. That they exist and are unique are theorems, `TraceExists.Stmt` and
  `TraceUnique.Stmt`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Boxes -/

/-- A box with faces parallel to the coordinate planes, given by two opposite corners. -/
@[ext] structure Box (d : ℕ) where
  lo : Vec d
  hi : Vec d

namespace Box

/-- The sides of the box have positive length. -/
def IsNondegenerate (O : Box d) : Prop := ∀ i, O.lo i < O.hi i

/-- The open box. -/
def toSet (O : Box d) : Set (Vec d) := {x | ∀ i, O.lo i < x i ∧ x i < O.hi i}

/-- The closed box. -/
def closedSet (O : Box d) : Set (Vec d) := {x | ∀ i, O.lo i ≤ x i ∧ x i ≤ O.hi i}

/-- The boundary of the box. -/
def boundary (O : Box d) : Set (Vec d) := O.closedSet \ O.toSet

end Box

/-- A cube as a box. The two open sets are the same by definition. -/
def Cube.toBox (Q : Cube d) : Box d :=
  ⟨fun i => Q.center i - Q.side / 2, fun i => Q.center i + Q.side / 2⟩

theorem Cube.toBox_toSet (Q : Cube d) : Q.toBox.toSet = Q.toSet := rfl

/-! ## The surface measure -/

/-- The point with `i`-th coordinate `t` and the other coordinates `y`. -/
def facePoint (i : Fin d) (t : ℝ) (y : {j : Fin d // j ≠ i} → ℝ) : Vec d :=
  fun j => if h : j = i then t else y ⟨j, h⟩

namespace Box

/-- The other coordinates of the points of the open faces normal to `e_i`. -/
def faceBase (O : Box d) (i : Fin d) : Set ({j : Fin d // j ≠ i} → ℝ) :=
  Set.univ.pi fun j => Set.Ioo (O.lo j) (O.hi j)

/-- The `(d-1)`-dimensional Lebesgue measure on the part of the plane `x_i = t` over the face. -/
def faceMeasure (O : Box d) (i : Fin d) (t : ℝ) : Measure (Vec d) :=
  (volume.restrict (O.faceBase i)).map (facePoint i t)

/-- The surface measure of the box: the sum over the `2 d` faces. -/
def surface (O : Box d) : Measure (Vec d) :=
  ∑ i, (O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i))

/-- The outer unit normal. On the edges, a null set, the value has no meaning. -/
def outerNormal (O : Box d) (x : Vec d) : Vec d :=
  fun i => if x i = O.hi i then 1 else if x i = O.lo i then -1 else 0

end Box

/-! ## Traces -/

/-- The divergence of a differentiable field. -/
def divergence (Φ : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∑ i, (fderiv ℝ Φ x) (Pi.single i 1) i

/-- `g ∈ L²(∂O)` is the trace of `u ∈ H¹(O)`: for all smooth fields `Φ`,
`∫_O (u div Φ + ∇u · Φ) = ∫_{∂O} g Φ · n`. -/
structure IsTrace (O : Box d) (u : H1Function O.toSet) (g : Vec d → ℝ) : Prop where
  memL2 : MemLp g 2 O.surface
  green : ∀ Φ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) Φ →
    ∫ x in O.toSet, (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x)) =
      ∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface

/-- `b ∈ L²(∂O)` is the normal trace of the field `j ∈ L²(O)`, and `div j = 0`: for all smooth
functions `φ`, `∫_O j · ∇φ = ∫_{∂O} b φ`. The tests supported in `O` give `div j = 0`. -/
structure IsNormalTrace (O : Box d) (j : Vec d → Vec d) (b : Vec d → ℝ) : Prop where
  field_memL2 : MemLp j 2 (volume.restrict O.toSet)
  memL2 : MemLp b 2 O.surface
  green : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    ∫ x in O.toSet, vecDot (j x) (fun i => (fderiv ℝ φ x) (Pi.single i 1)) =
      ∫ x, b x * φ x ∂O.surface

/-- `b ∈ L²(∂O ∖ Γ)` is the normal trace of `j ∈ L²(O)` on `∂O ∖ Γ`, and `div j = 0`. The tests are
the smooth functions that vanish on `Γ`; nothing is claimed about `j` at `Γ`. In Section 3, `O` is
a patch and `Γ` is the part of `∂O` inside the cell. For empty `Γ` this is `IsNormalTrace`. -/
structure IsNormalTraceOff (O : Box d) (Γ : Set (Vec d)) (j : Vec d → Vec d) (b : Vec d → ℝ) :
    Prop where
  field_memL2 : MemLp j 2 (volume.restrict O.toSet)
  memL2 : MemLp b 2 (O.surface.restrict Γᶜ)
  green : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ x ∈ Γ, φ x = 0) →
    ∫ x in O.toSet, vecDot (j x) (fun i => (fderiv ℝ φ x) (Pi.single i 1)) =
      ∫ x in Γᶜ, b x * φ x ∂O.surface

theorem isNormalTraceOff_empty {O : Box d} {j : Vec d → Vec d} {b : Vec d → ℝ} :
    IsNormalTraceOff O ∅ j b ↔ IsNormalTrace O j b := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by simpa using h2, fun φ hφ => by simpa using h3 φ hφ (by simp)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by simpa using h2, fun φ hφ _ => by simpa using h3 φ hφ⟩

end

end HDHC
