module

public import HDHC.Defs.Cell.Contacts

/-!
# The squares on the faces of a cube are a contact system
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The open squares of side `3^{-n} side Q` on the faces of a cube `Q` are disjoint and cover `∂Q`
up to a null set. Their area is `ω_x (side Q)^{d-1}`, which is `ω_x` for a unit cell. -/
def CellContacts.Stmt : Prop :=
  ∀ (d : ℕ) (Q : Cube d), 0 < Q.side → ∀ (n : ℕ) (σ : ℝ), 0 < σ →
    (Q.contacts n σ).IsValid Q.toBox ∧
    ∀ x : Terminal d n, Q.toBox.surface.real (Q.square x) = contactArea d n * Q.side ^ (d - 1)

end HDHC
