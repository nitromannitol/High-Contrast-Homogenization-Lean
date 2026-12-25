import HDHCPlane.Defs.Rate

/-!
# Lemma `l:var`: averaging of the local fields

Inputs: Comparison, Mean, HeatPotential, Exponents, IsUnitRangeLaw (pairwise independence).
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S28, `l:var`. Under the hypotheses of `Comparison.Stmt`,
`sup_z ‖D_R(z)‖_{L²} ≤ C Λ^m M' R^{-α-κ/160}` for `R ≥ C₂ Λ^{m₂}`. The finite
`eLpNorm` contains measurability, from `AverageMeasurable.Stmt`. -/
def Averaging.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m₂ m : ℕ, ∀ M : ℝ≥0∞ → ℝ, ∃ C₂ C : ℝ, 1 ≤ C₂ ∧ 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ α M' : ℝ, c.κ ≤ α → α ≤ 3 / 5 → 1 ≤ M' → HasRate D P 2 α M' →
        ∀ R : ℝ, C₂ * Λ ^ m₂ ≤ R → ∀ z : Vec 2,
          eLpNorm (fun a => opNorm (D.Dev R z a)) 2 P ≤
            ENNReal.ofReal (C * Λ ^ m * M' * R ^ (-α - c.κ / 160))

end HDHC.Plane
