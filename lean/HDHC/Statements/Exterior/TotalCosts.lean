module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The sums of the costs and of the energies

Lemma E42 and the decay lemma.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E42.1 with weights, the last claim of E45d: the sum of `H_*^w d_z^+` over all cells is
`V₀⁻¹`-tame and the sum of `H_*^w e_z^+` is `U^{12τ} V_t`-tame, for every enlargement and every
power of the weights. Inputs: `PlainCosts`, `LossMoments` in the ball of radius `U^10` and
`FarCosts` outside. -/
def TotalCosts.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (ρ : ℕ) (w : ℝ), 0 ≤ w → ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → HasLossProfile prof D.K D.F.U (fun x => ∑' z, D.nearCost ρ w x z)
          (ENNReal.ofReal D.testVol⁻¹) D.V.law ∧
        HasLossProfile prof D.K D.F.U (fun x => ∑' z, D.nearEnergy ρ w x z)
          (ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol)) D.V.law

end HDHC
