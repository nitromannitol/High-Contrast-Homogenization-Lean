import HDHCPlane.Defs.Rate

/-!
# Proposition `p:step`: one step

Inputs: Averaging, Orthogonality, Base. Follows from the inputs by an assembly checked in Lean, in
`Proofs`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S29, `p:step`: `𝖧_2(α, M')` with `κ ≤ α ≤ 3/5` and `M' ≥ 1` implies
`𝖧_2(α + κ/160, C Λ^m M')`, with `C = C(γ, K)` and `m = m(γ)` that do not depend on `α` and `M'`. -/
def Step.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m : ℕ, ∀ M : ℝ≥0∞ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ α M' : ℝ, c.κ ≤ α → α ≤ 3 / 5 → 1 ≤ M' → HasRate D P 2 α M' →
        HasRate D P 2 (α + c.κ / 160) (C * Λ ^ m * M')

end HDHC.Plane
