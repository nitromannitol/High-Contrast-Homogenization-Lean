import HDHCPlane.Defs.Kernel

/-!
# The decay hypothesis `𝖧_p(α, M)`

(e:pl.H), the choice (e:pl.map) of the exponents.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

noncomputable section

/-- `𝖧_p(α, M)`: `‖V_r(y)‖_{L^p} + ‖W_r(y)‖_{L^p} ≤ M r^{-α}` for every `r ≥ 1` and `y`. The ranges
`p ≥ 2`, `0 < α ≤ 61/100` and `M ≥ 1` are hypotheses where they are used. The `eLpNorm` of Mathlib
is `∞` for a function that is not almost everywhere measurable, so the bound contains the
measurability of `|V_r(y)|` and `|W_r(y)|`; it comes from `AverageMeasurable.Stmt`. -/
def HasRate (D : HomData) (P : Measure (CoeffSpace 2)) (p : ℝ≥0∞) (α M : ℝ) : Prop :=
  ∀ (y : Vec 2) (r : ℝ), 1 ≤ r →
    eLpNorm (fun a => opNorm (D.V r y a)) p P + eLpNorm (fun a => opNorm (D.W r y a)) p P ≤
      ENNReal.ofReal (M * r ^ (-α))

/-- `ς = α ν + μ` with `ν = κ/2` and `μ = κ/160`, (e:pl.map). -/
def expShort (κ α : ℝ) : ℝ := α * (κ / 2) + κ / 160

end

end HDHC.Plane
