import HDHCPlane.Defs.Basic

/-!
# Lemma `l:sym` for good cubes

The identities for `A(Q)` are proved in the foundation: `responseForm_transpose` and
`ResponseRescaling.proof`.

Inputs: ResponseRescaling, responseForm_transpose. Proved in `Proofs`.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S1, `l:sym`, the statement on good cubes. A cube is `Λ`-good for `𝐚ᵀ` if and only if it is
`Λ`-good for `𝐚`; a `Λ`-good cube for `𝐚` is `2 (1 + |H|²) Λ`-good for `𝐚 - H`, `H` skew; and a
descendant of side `h'` of a `Λ`-good cube of side `h` is `Λ (h / h')^γ`-good. -/
def GoodSymmetry.Stmt : Prop :=
  ∀ (γ Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), 0 ≤ γ →
    (IsGood γ Λ Q (transposeCoeff a) ↔ IsGood γ Λ Q a) ∧
    (∀ (H : Mat 2) (hH : IsSkewMat H), IsGood γ Λ Q a →
      IsGood γ (2 * (1 + opNorm H ^ 2) * Λ) Q (rescaleCoeff 1 one_pos H hH a)) ∧
    ∀ Q' : Cube 2, IsTriadicDescendant Q Q' → IsGood γ Λ Q a →
      IsGood γ (Λ * (Q.side / Q'.side) ^ γ) Q' a

end HDHC.Plane
