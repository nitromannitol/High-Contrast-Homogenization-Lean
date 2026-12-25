import HDHCPlane.Defs.Rate

/-!
# Lemma `l:mean`: the mean of `D_r`

Inputs: PeriodicKernel, HeatPotential, AverageStationary, AverageMeasurable.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S24, `l:mean`. Assume `𝖧_2(α, M')` for some `α ∈ (0, 61/100]` and `M' ≥ 1`. For `r ≥ 1` every
entry of `𝔼 D_r(y)` is at most `C Λ M' r^{-2}`. The entries are integrable by `𝖧_2` and
`AverageMeasurable.Stmt`. -/
def Mean.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∀ M : ℝ≥0∞ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ α M' : ℝ, 0 < α → α ≤ 61 / 100 → 1 ≤ M' → HasRate D P 2 α M' →
        ∀ (r : ℝ) (y : Vec 2) (j i : Fin 2), 1 ≤ r →
          Integrable (fun a => D.Dev r y a j i) P ∧
            |∫ a, D.Dev r y a j i ∂P| ≤ C * Λ * M' * (r ^ 2)⁻¹

end HDHC.Plane
