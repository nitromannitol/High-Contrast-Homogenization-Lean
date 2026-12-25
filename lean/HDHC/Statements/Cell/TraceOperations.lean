module

public import HDHC.Defs.Cell.Boundary
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Traces of products and of truncations

Used without a statement.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- For a Lipschitz function `ψ`, the product `ψ u` is in `H¹(O)` with gradient `u ∇ψ + ψ ∇u` and
trace `ψ g`. The truncation `max(u - c, 0)` is in `H¹(O)` with gradient `1_{u > c} ∇u` and trace
`max(g - c, 0)`. -/
def TraceOperations.Stmt : Prop :=
  ∀ (d : ℕ) (O : Box d), O.IsNondegenerate → ∀ (u : H1Function O.toSet) (g : Vec d → ℝ),
    IsTrace O u g →
      (∀ (ψ : Vec d → ℝ) (K : NNReal), LipschitzWith K ψ →
        ∃ w : H1Function O.toSet, (∀ x, w.toFun x = ψ x * u.toFun x) ∧
          (∀ x i, w.grad x i = u.toFun x * (fderiv ℝ ψ x) (Pi.single i 1) + ψ x * u.grad x i) ∧
          IsTrace O w fun x => ψ x * g x) ∧
      ∀ c : ℝ, ∃ w : H1Function O.toSet, (∀ x, w.toFun x = max (u.toFun x - c) 0) ∧
        (∀ x, w.grad x = {y | c < u.toFun y}.indicator u.grad x) ∧
        IsTrace O w fun x => max (g x - c) 0

end HDHC
