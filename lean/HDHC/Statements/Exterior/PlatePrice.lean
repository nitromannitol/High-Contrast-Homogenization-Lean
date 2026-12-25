module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The price of a plate
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E34. The energy of the equilibrium function between `𝖡₁(y)` and `𝖡₂(y)`, which is the total
charge of a plate, is `r U^{6κ}`-tame, uniformly in `y`, and `μ Σ m` over the terminals of `𝖡₈(y)`
is `r`-tame. The proof compares with the level `Z = U^{9/10-5κ}`: inputs are `ChainExistence` for a
reduction at this level and the correction C3a at `Z` for the load of a cutoff. -/
def PlatePrice.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ y : Vec 4,
        (∀ 𝔥 : Sample 4 S → Contact 4 n → ℝ,
          (∀ᵐ x ∂D.V.law, IsEquilibrium (D.env.field x) (D.box 1 y) (D.box 2 y) (𝔥 x)) →
          HasLossProfile prof D.K D.F.U
            (fun x => (globalNet fun z => (D.env.field x z)ᵀ).energySum (𝔥 x))
            (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law) ∧
        HasLossProfile prof D.K D.F.U
          (fun x => ENNReal.ofReal D.t⁻¹ * ∑' z : D.box 8 y, ∑ a, ENNReal.ofReal
            (D.m x (glue z.1 a))) (ENNReal.ofReal (D.F.U ^ (9 / 20 : ℝ))) D.V.law

end HDHC
