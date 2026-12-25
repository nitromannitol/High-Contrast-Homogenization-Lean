module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The costs and energies far from the data

Lemma E42 and the decay lemma.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E42.2 and the second claim of E45d. In every `L^p` the sum of `H_*^w d_z^+` over the cells
outside `x₀ + ½ U^τ 𝓑` is `V₀⁻¹` times a negligible quantity, and the sum of `H_*^w e_z^+` over the
cells at distance more than `U^10` from `x₀` is negligible. Inputs: `PlainCosts`, the nested boxes
of C17a for the reversed walk, the decay of `w` in one sample (T3.12a), the hitting bound (5.5).2
and `CellEnergyBound`. -/
def FarCosts.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (ρ : ℕ) (w a j : ℝ), 0 ≤ w → 1 ≤ a → 0 ≤ j → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
        lqNorm a (fun x => ∑' z : {z // intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2)},
            D.nearCost ρ w x z) D.V.law ≤
          ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j) / D.testVol) ∧
        lqNorm a (fun x => ∑' z : {z // z ∉ D.ball (D.F.U ^ 10)}, D.nearEnergy ρ w x z) D.V.law ≤
          ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j))

end HDHC
