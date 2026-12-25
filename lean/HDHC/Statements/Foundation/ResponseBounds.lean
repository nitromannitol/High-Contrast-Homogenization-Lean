module

public import HDHC.Defs.Foundation

/-!
# Bounds of `A(Q)` by ellipticity constants

The numbers are not in the paper.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- If the field is elliptic with constants `λ ≤ Λ` almost everywhere in `Q`, then
`(λ/2) |p|² + (2Λ)⁻¹ |q|² ≤ A(Q)[(p, q)] ≤ 2Λ |p|² + 2λ⁻¹ |q|²`. -/
def ResponseBounds.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffSpace d) (Q : Cube d), 0 < Q.side → ∀ lam Lam : ℝ,
    (∀ᵐ x ∂volume, x ∈ Q.toSet → IsEllipticMatrix lam Lam (a.field x)) →
    ∀ p q : Vec d,
      lam / 2 * vecNormSq p + (2 * Lam)⁻¹ * vecNormSq q ≤ responseForm Q.toSet a.field (p, q) ∧
      responseForm Q.toSet a.field (p, q) ≤ 2 * Lam * vecNormSq p + 2 * lam⁻¹ * vecNormSq q

end HDHC
