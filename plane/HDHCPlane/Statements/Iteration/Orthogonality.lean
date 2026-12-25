import HDHCPlane.Defs.Rate

/-!
# Lemma `l:orth`: orthogonality

Inputs: Oscillation, PeriodicKernel, HeatPotential, AverageStationary, AverageMeasurable.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S23, `l:orth`. Assume `𝖧_2(α, M')` for some `α ∈ (0, 61/100]` and `M' ≥ 1`. For `r ≥ √2` `𝔼
∫_{C_0} |V_r|² + |W_r|² ≤ C Λ² 𝔼 ∫_{C_0} |D_r|²`, and with `r' = (r² + 1)^{1/2}` `‖V_{r'}(y)‖_{L²} +
‖W_{r'}(y)‖_{L²} ≤ C Λ sup_z ‖D_r(z)‖_{L²}`. The constant does not depend on `α` and `M'`. The
integral over the cell is taken outside the expectation. -/
def Orthogonality.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∀ M : ℝ≥0∞ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ α M' : ℝ, 0 < α → α ≤ 61 / 100 → 1 ≤ M' → HasRate D P 2 α M' → ∀ r : ℝ, √2 ≤ r →
        ∫⁻ y in (unitCell (0 : Fin 2 → ℤ)).toSet, ∫⁻ a,
            ENNReal.ofReal (opNorm (D.V r y a) ^ 2 + opNorm (D.W r y a) ^ 2) ∂P ≤
          ENNReal.ofReal (C * Λ ^ 2) * ∫⁻ y in (unitCell (0 : Fin 2 → ℤ)).toSet, ∫⁻ a,
            ENNReal.ofReal (opNorm (D.Dev r y a) ^ 2) ∂P ∧
        ∀ y : Vec 2,
          eLpNorm (fun a => opNorm (D.V √(r ^ 2 + 1) y a)) 2 P +
              eLpNorm (fun a => opNorm (D.W √(r ^ 2 + 1) y a)) 2 P ≤
            ENNReal.ofReal (C * Λ) * ⨆ z : Vec 2, eLpNorm (fun a => opNorm (D.Dev r z a)) 2 P

end HDHC.Plane
