module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The sums of the costs and energies without weights
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E42.1: the sum of the local costs is `V₀⁻¹`-tame, and the sum of the energies is `U^{12τ}
V_t`-tame. This is the first step; `FarCosts` and then `TotalCosts` follow from it. Inputs:
`CorrectionPrice` with the correction C3a at the level `W`, the energy inequality for `u`,
`ThinScales`. -/
def PlainCosts.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ k : ℕ, ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D →
        HasLossProfile prof D.K D.F.U (fun x => ∑' z, ENNReal.ofReal (D.cost x z))
          (ENNReal.ofReal D.testVol⁻¹) D.V.law ∧
        HasLossProfile prof D.K D.F.U (fun x => ∑' z, ENNReal.ofReal (D.energy k x z))
          (ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol)) D.V.law

end HDHC
