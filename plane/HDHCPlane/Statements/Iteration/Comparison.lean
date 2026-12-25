import HDHCPlane.Defs.Local
import HDHCPlane.Defs.Rate

/-!
# Lemma `l:cmp`: comparison with a local field of matrices

Inputs: Localization, LocalProjection, AverageMeasurable, Oscillation, Base, Exponents,
FourthMoment.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S27, `l:cmp`. Assume `𝖧_2(α, M')`, `κ ≤ α ≤ 3/5`, and let `R ≥ C₂ Λ^{m₂}`, `r = R^{1-κ/2}`, `ϱ =
R^{1-ς}`, and `T` the side that belongs to `ϱ`. There is a random field `𝐀(y)` of matrices such that
on `P_k` it is a jointly measurable function of `y` and of the restriction of `𝐚` to `U_k`, with
`|𝐀(y) - s̄| ≤ 3 Λ` and `‖𝐀(y) - s̄ - D_r(y)‖_{L²} ≤ C Λ^m M' R^{-α-κ/160}`. In the text `𝐀 = F G⁻¹`
on the event that `G` is close to `I` and `F` to `s̄`, and `𝐀 = s̄` otherwise. Only the properties
stated here are used in `Averaging.Stmt`. The finite
`eLpNorm` contains measurability, from `AverageMeasurable.Stmt`. -/
def Comparison.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m₂ m : ℕ, ∀ M : ℝ≥0∞ → ℝ, ∃ C₂ C : ℝ, 1 ≤ C₂ ∧ 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ α M' : ℝ, c.κ ≤ α → α ≤ 3 / 5 → 1 ≤ M' → HasRate D P 2 α M' →
        ∀ R T : ℝ, C₂ * Λ ^ m₂ ≤ R → IsLocalSide Λ (R ^ (1 - expShort c.κ α)) T →
          ∃ A : Vec 2 → CoeffSpace 2 → Mat 2,
            (∀ (k : Fin 2 → ℤ) (j i : Fin 2),
              Measurable[(inferInstance : MeasurableSpace (Vec 2)).prod
                (coeffSigma 2 (localCube T k).toSet)]
                ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator
                  fun z => A z.1 z.2 j i)) ∧
            (∀ y a, opNorm (A y a - D.sbar) ≤ 3 * Λ) ∧
            ∀ y : Vec 2,
              eLpNorm (fun a => opNorm (A y a - D.sbar - D.Dev (R ^ (1 - c.κ / 2)) y a)) 2 P ≤
                ENNReal.ofReal (C * Λ ^ m * M' * R ^ (-α - c.κ / 160))

end HDHC.Plane
