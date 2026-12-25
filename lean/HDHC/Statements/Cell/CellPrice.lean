module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Network.Price

/-!
# Lemma 2.1: the price is the energy of the cell with its contacts

For every contact system. The unit cell is the case `Cube.contacts`, by `CellContacts.Stmt`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- **Lemma 2.1.** For a voltage `f` and a current `h` of total zero, the price `𝒬_Λ(f, h)` is the
minimum of the energy (2.3) over `u ∈ H¹(O)`, with trace `g`, and over `j ∈ L²(O)` with `div j = 0`
and a normal trace `b ∈ L²(∂O)` whose integral over the patch of `x` is `h(x)`, for each `x`. -/
def CellPrice.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (O : Box d), O.IsNondegenerate → ∀ a : CoeffField d,
    IsEllipticOn O.toSet a → ∀ (X : Type) [Fintype X] (𝒦 : ContactSystem d X), 𝒦.IsValid O →
      ∀ Λ : Matrix X X ℝ, IsRobinMap O 𝒦 a Λ → ∀ f h : X → ℝ, IsZeroTotal h →
        IsLeast {r : ℝ | ∃ (u : H1Function O.toSet) (g : Vec d → ℝ) (j : Vec d → Vec d)
          (b : Vec d → ℝ), IsTrace O u g ∧ IsNormalTrace O j b ∧
            (∀ x, ∫ y in 𝒦.patch x, b y ∂O.surface = h x) ∧
            r = contactEnergy O 𝒦 a (fun y => (u.grad y, j y)) f g b} (price Λ f h)

end HDHC
