import HDHCPlane.Defs.Rate

/-!
# Lemma `l:osc`: oscillation of the correctors

Inputs: GaussKernel, HeatPotential, Growth, AverageMeasurable.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S22, `l:osc`. Assume `𝖧_p(α, M')`. Then `‖ϱ⁻¹ ‖φ_e - ⨍_{E_ϱ(y)} φ_e‖_{E_ϱ(y)}‖_{L^p} ≤ C Λ^m M'
ϱ^{-α} |e|` for `ϱ ≥ 2`, and `‖φ_e * g_{t²}(x) - φ_e * g_{t²}(0)‖_{L^p} ≤ C Λ^m M' ϱ^{1-α} |e|` for
`√2 ≤ t ≤ ϱ` and `|x| ≤ ϱ`. Here `m = m(γ)` and `C = C(p, γ, K)`; neither depends on `α`. The finite
`eLpNorm` contains measurability, from `AverageMeasurable.Stmt`. -/
def Oscillation.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m : ℕ, ∀ (M : ℝ≥0∞ → ℝ) (p : ℝ≥0∞), 2 ≤ p → p ≠ ∞ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ α M' : ℝ, 0 < α → α ≤ 61 / 100 → 1 ≤ M' → HasRate D P p α M' → ∀ e : Vec 2,
        (∀ (y : Vec 2) (ϱ : ℝ), 2 ≤ ϱ →
          eLpNorm (fun a => ϱ⁻¹ * oscNorm (ellipse D.q y ϱ) ((D.phi a).valAt e)) p P ≤
            ENNReal.ofReal (C * Λ ^ m * M' * ϱ ^ (-α) * vecLen e)) ∧
        ∀ (t ϱ : ℝ) (x : Vec 2), √2 ≤ t → t ≤ ϱ → vecLen x ≤ ϱ →
          eLpNorm (fun a => heat D.q (t ^ 2) ((D.phi a).valAt e) x -
            heat D.q (t ^ 2) ((D.phi a).valAt e) 0) p P ≤
              ENNReal.ofReal (C * Λ ^ m * M' * ϱ ^ (1 - α) * vecLen e)

end HDHC.Plane
