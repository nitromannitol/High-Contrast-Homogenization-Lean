module

public import HDHC.Defs.Cell.RefinedFields

/-!
# Compositions of a function in `H¹` with a smooth map

Node D-comp.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Let `W` be smooth with `|∂_a W| ≤ l₀`, `|∂_x W| ≤ l₁ (1 + |a|)` on the closed box. For `u ∈ H¹`
with trace `g` the function `W(x, u)` is in `H¹`, with the gradient `∂_x W + ∂_a W ∇u` and the
trace `W(x, g)`. If `u_k → u` in `H¹`, then `W(x, u_k) → W(x, u)` in `H¹`, and the traces converge
in `L²`. -/
def Composition.Stmt : Prop :=
  ∀ (d m : ℕ) (O : Box d), O.IsNondegenerate → ∀ (W : Vec d → Volt m → ℝ) (l₀ l₁ : ℝ),
    IsSmoothMap W → HasLinearGrowth O.closedSet l₀ l₁ W →
      (∀ (u : Fin m → H1Function O.toSet) (g : Fin m → Vec d → ℝ), (∀ i, IsTrace O (u i) (g i)) →
        ∃ w : H1Function O.toSet, (∀ x, w.toFun x = W x (valueOf u x)) ∧
          (∀ x, w.grad x = compGrad W u x) ∧ IsTrace O w fun x => W x (voltOf g x)) ∧
      ∀ (u : ℕ → Fin m → H1Function O.toSet) (v : Fin m → H1Function O.toSet)
        (g : ℕ → Fin m → Vec d → ℝ) (h : Fin m → Vec d → ℝ),
        (∀ k i, IsTrace O (u k i) (g k i)) → (∀ i, IsTrace O (v i) (h i)) →
        (∀ i, TendstoH1 (fun k => u k i) (v i)) →
          ∀ (w : ℕ → H1Function O.toSet) (w' : H1Function O.toSet),
            (∀ k x, (w k).toFun x = W x (valueOf (u k) x)) →
            (∀ k x, (w k).grad x = compGrad W (u k) x) →
            (∀ x, w'.toFun x = W x (valueOf v x)) → (∀ x, w'.grad x = compGrad W v x) →
              TendstoH1 w w' ∧
              Filter.Tendsto (fun k => eLpNorm (fun x => W x (voltOf (g k) x) - W x (voltOf h x)) 2
                O.surface) Filter.atTop (nhds 0)

end HDHC
