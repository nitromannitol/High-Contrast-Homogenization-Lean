import HDHCPlane.Defs.Kernel

/-!
# The bumps `β_r`

Part.

Inputs: none.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S15, the bumps. `β_r` is an even probability density in `C²` that vanishes off `E_r`, with
`‖β_r‖₂ ≤ C r⁻¹`, `‖∇β_r‖₂ ≤ C r⁻²` and `|∇β_r| ≤ C r⁻³`. The constant is numerical. -/
def BumpKernel.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ r : ℝ, 0 < r →
    ContDiff ℝ 2 (bump q r) ∧ (∀ x, 0 ≤ bump q r x) ∧ (∀ x, bump q r (-x) = bump q r x) ∧
    (∀ x, x ∉ ellipse q 0 r → bump q r x = 0) ∧ ∫ x, bump q r x = 1 ∧
    intNorm Set.univ (bump q r) ≤ C * r⁻¹ ∧
    intNormVec Set.univ (grad (bump q r)) ≤ C * (r ^ 2)⁻¹ ∧
    ∀ x, vecLen (grad (bump q r) x) ≤ C * (r ^ 3)⁻¹

end HDHC.Plane
