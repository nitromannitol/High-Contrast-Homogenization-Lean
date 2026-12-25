import HDHCPlane.Defs.Rate

/-!
# Lemma `l:base`: the starting rate

Inputs: AverageBounds, AverageMeasurable.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S21, `l:base`: `𝖧_p(κ, C(p, γ, K) Λ^m)` holds for every finite `p ≥ 2`, with `m = m(γ)`. The
finite `eLpNorm` contains measurability, from `AverageMeasurable.Stmt`. -/
def Base.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m : ℕ, ∀ (M : ℝ≥0∞ → ℝ) (p : ℝ≥0∞), 2 ≤ p → p ≠ ∞ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData),
      IsHomLaw c M Λ P D → HasRate D P p c.κ (C * Λ ^ m)

end HDHC.Plane
