module

public import HDHC.Defs.Cell.Contacts

/-!
# The Robin map is a network

For every contact system.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

/-- The Robin map exists and is unique. It is an irreducible network, and the coefficient `𝐚ᵀ` has
the map `Λᵀ`. -/
def RobinNetwork.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (O : Box d), O.IsNondegenerate → ∀ a : CoeffField d,
    IsEllipticOn O.toSet a → ∀ (X : Type) [Fintype X] (𝒦 : ContactSystem d X), 𝒦.IsValid O →
      (∃! Λ : Matrix X X ℝ, IsRobinMap O 𝒦 a Λ) ∧
      ∀ Λ : Matrix X X ℝ, IsRobinMap O 𝒦 a Λ →
        IsNetwork Λ ∧ IsIrreducible Λ ∧ IsRobinMap O 𝒦 (fun x => (a x)ᵀ) Λᵀ

end HDHC
