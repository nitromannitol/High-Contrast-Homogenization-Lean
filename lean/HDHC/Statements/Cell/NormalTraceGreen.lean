module

public import HDHC.Defs.Cell.Boundary

/-!
# Integration by parts for a current and a function of `H¹`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- `∫_O j · ∇v = ∫_{∂O} b h` for a current `j` with normal trace `b` and `v ∈ H¹(O)` with trace
`h`. If `O` is a box in a box `Q` and the normal trace is known only off the part `Γ = ∂O ∖ ∂Q` of
the boundary, the formula holds for `v` with zero trace on `Γ`. (For an arbitrary set `Γ` it can
fail.) -/
def NormalTraceGreen.Stmt : Prop :=
  ∀ (d : ℕ) (O : Box d), O.IsNondegenerate →
    (∀ (j : Vec d → Vec d) (b : Vec d → ℝ), IsNormalTrace O j b →
      ∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O v h →
        ∫ x in O.toSet, vecDot (j x) (v.grad x) = ∫ x, b x * h x ∂O.surface) ∧
    ∀ (Q : Box d), O.toSet ⊆ Q.toSet → ∀ (j : Vec d → Vec d) (b : Vec d → ℝ),
      IsNormalTraceOff O (O.boundary \ Q.boundary) j b →
        ∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O v h →
          h =ᵐ[O.surface.restrict (O.boundary \ Q.boundary)] 0 →
            ∫ x in O.toSet, vecDot (j x) (v.grad x) =
              ∫ x in (O.boundary \ Q.boundary)ᶜ, b x * h x ∂O.surface

end HDHC
