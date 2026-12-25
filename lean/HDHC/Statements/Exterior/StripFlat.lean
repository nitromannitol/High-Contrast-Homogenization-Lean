module

public import HDHC.Defs.Exterior.Trial

/-!
# The strip of the flat pair

The case `U = 0`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E29 for `U = 0`, for every `d ≥ 3`: the flat pair with a multiplier `ξ` of a strip of width
`w ≥ 1` costs at most `(2K)^C |b|² w` per area, at every level `F`. By (6.22), `|b|² ≤
(2K)^C U 𝒢_U(b)`, and the bound is stated in this form. -/
def StripFlat.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c : ℝ), 3 ≤ d → 1 ≤ c → ∀ (ρ : Vec d → ℝ) (M : ℕ → ℝ), IsBump ρ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ (b : BlockVec d) (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) (ξ : Vec d → ℝ), 1 ≤ L → 1 ≤ w →
        IsStrip z₀ L w M ξ →
        HasCost V F z₀ L (fun _ z a => kernelMean ρ 1 ξ (intVec z + a.point) * cellFlatVolt b.1 a)
          (fun _ z a => kernelMean ρ 1 ξ (intVec z + a.point) * flatCurrent b.2 a)
          (ENNReal.ofReal ((2 * K) ^ C * (w * F.U * F.form b * (L : ℝ) ^ (d - 1))))

end HDHC
