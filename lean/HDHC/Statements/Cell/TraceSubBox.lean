module

public import HDHC.Defs.Cell.Boundary

/-!
# Traces on a box in a box

Used without a statement.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Let `O` be a box in a box `Q`. The two surface measures agree on the common part of the
boundaries. The trace of a restriction to `O` is there the trace of the function on `Q`. A function
of `H¹(O)` with zero trace on `∂O ∖ ∂Q` extends by zero to `H¹(Q)`, and so does its trace. -/
def TraceSubBox.Stmt : Prop :=
  ∀ (d : ℕ) (O Q : Box d), O.IsNondegenerate → Q.IsNondegenerate → O.toSet ⊆ Q.toSet →
    O.surface.restrict Q.boundary = Q.surface.restrict O.boundary ∧
    (∀ (u : H1Function Q.toSet) (g : Vec d → ℝ), IsTrace Q u g →
      ∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O v h →
        v.toFun =ᵐ[volume.restrict O.toSet] u.toFun → h =ᵐ[O.surface.restrict Q.boundary] g) ∧
    ∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O v h →
      h =ᵐ[O.surface.restrict (O.boundary \ Q.boundary)] 0 →
        ∃ w : H1Function Q.toSet, w.toFun = O.toSet.indicator v.toFun ∧
          w.grad = O.toSet.indicator v.grad ∧ IsTrace Q w (O.boundary.indicator h)

end HDHC
