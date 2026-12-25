module

public import HDHC.Defs.Cell.Contacts

/-!
# The forward problem on a box with contacts

For every contact system.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The forward problem has a solution, unique almost everywhere in `O` and on `∂O`. If `f ≥ 0`,
then `u ≥ 0` and its trace is nonnegative. The constant voltage `c` has the solution `u = c`.
Linearity in `f` follows from uniqueness. -/
def ForwardExtension.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (O : Box d), O.IsNondegenerate → ∀ a : CoeffField d,
    IsEllipticOn O.toSet a → ∀ (X : Type) [Fintype X] (𝒦 : ContactSystem d X), 𝒦.IsValid O →
      ∀ f : X → ℝ,
        (∃ (u : H1Function O.toSet) (g : Vec d → ℝ), IsForwardExtension O 𝒦 a f u g) ∧
        ∀ (u : H1Function O.toSet) (g : Vec d → ℝ), IsForwardExtension O 𝒦 a f u g →
          (∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsForwardExtension O 𝒦 a f v h →
            u.toFun =ᵐ[volume.restrict O.toSet] v.toFun ∧
            u.grad =ᵐ[volume.restrict O.toSet] v.grad ∧ g =ᵐ[O.surface] h) ∧
          ((∀ x, 0 ≤ f x) →
            (∀ᵐ y ∂volume.restrict O.toSet, 0 ≤ u.toFun y) ∧ ∀ᵐ y ∂O.surface, 0 ≤ g y) ∧
          ∀ c : ℝ, (∀ x, f x = c) →
            (∀ᵐ y ∂volume.restrict O.toSet, u.toFun y = c) ∧ ∀ᵐ y ∂O.surface, g y = c

end HDHC
