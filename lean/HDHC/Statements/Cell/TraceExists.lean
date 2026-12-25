module

public import HDHC.Defs.Cell.Boundary

/-!
# Existence of the trace, and its bound

Used without a statement. Ruling:
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Every `u ∈ H¹(O)` has a trace in `L²(∂O)`. For a constant `c` that depends on the box only,
`∫_{∂O} g² ≤ c (δ⁻¹ ∫_O u² + δ ∫_O |∇u|²)` for all `0 < δ ≤ 1`. -/
def TraceExists.Stmt : Prop :=
  ∀ (d : ℕ) (O : Box d), O.IsNondegenerate →
    (∀ u : H1Function O.toSet, ∃ g : Vec d → ℝ, IsTrace O u g) ∧
    ∃ c : ℝ, ∀ (u : H1Function O.toSet) (g : Vec d → ℝ), IsTrace O u g →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∫ x, g x ^ 2 ∂O.surface ≤
          c * (δ⁻¹ * (∫ x in O.toSet, u.toFun x ^ 2) + δ * ∫ x in O.toSet, vecNormSq (u.grad x))

end HDHC
