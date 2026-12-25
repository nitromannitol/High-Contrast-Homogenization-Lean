module

public import HDHC.Defs.Exterior.Cut

/-!
# The energy in a thin slab
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E41. For every phase, the largest sum of `e_z` over a slab of width `b̂` in a neighborhood of
the near set, divided by `V_t`, is `U^{-1/40}`-tame, uniformly in the phase. The enlargement `k` in
`e_z` and the width `ρ` of the neighborhood come before the profile. The claim for the exceptional
event and the one with powers of the weights follow from it with Hölder's inequality. Inputs:
`LocalEnergy` at the shifted boxes, `ThinScales`, stationarity, `BoundedSumTail`. -/
def SlabEnergy.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ k ρ : ℕ, ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ lam : ℝ,
        HasLossProfile prof D.K D.F.U
          (fun x => ENNReal.ofReal D.vol⁻¹ * ⨆ j : ℤ,
            ∑' z : {z // z ∈ latticeNbhd ρ D.nearCells ∧ lam + j * D.spacing - ρ ≤ D.coord z ∧
              D.coord z ≤ lam + (j + 1) * D.spacing + ρ}, ENNReal.ofReal (D.energy k x z))
          (ENNReal.ofReal (D.F.U ^ (-(1 / 40) : ℝ))) D.V.law

end HDHC
