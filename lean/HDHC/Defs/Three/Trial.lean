module

public import HDHC.Defs.Compact.FirstList
public import HDHC.Defs.Exterior.Trial

/-!
# The exterior trial with the shape exponent `e = 1/2`

The trial is that of Section 9, `Defs/Exterior/Trial.lean`, with other widths and other lists.

* The width of the ramps is `w_U = (2K)^{C_w} U^{β + 1/2}`, `β = 1/2 + ε/3`. Consecutive widths
  have the ratio at most `2^{4/3}`, so a strip reaches to the distance `2 · 2^{4/3} w ≤ 6 w`, and
  not only to `4 w` as in `IsStrip`.
* There is one list of levels, `1 = Z_0`, …, `Z_N = U`, and its last level is `U` itself. So the
  last mean of a strip is `P_{L_U}`; there is no level `U^{1-η}` and no second list. The data of C10
  are `listCut` of `Defs/Compact/FirstList.lean`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-- `w_U = (2K)^{C_w} U^{β + 1/2}`. -/
def Level.rampWidth (F : Level d n S) (β Cw K : ℝ) : ℝ := (2 * K) ^ Cw * F.U ^ (β + 1 / 2)

/-- A multiplier `ξ` of a strip of width `w`, as `IsStrip`, but zero only at distance at least `6w`
from the boundary. The case of the top level is `ξ = r_w - 1`; it has no compact support. -/
structure IsWideStrip (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) (M : ℕ → ℝ) (ξ : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ξ
  eq_zero : ∀ y ∈ innerBox z₀ L (6 * w), ξ y = 0
  grad_eq_zero : ∀ y ∉ innerBox z₀ L w, vecGrad ξ y = 0
  deriv_le : ∀ (k : ℕ) (j : Fin k → Fin d) y, |coordDeriv (w • 1) j ξ y| ≤ M k

/-- The list of levels of a level `F`: `1 = Z_0`, …, `Z_N = U`, successive reductions with ratio at
most `U^{1/N}`; the last member is `F`. The existence is `exists_isLevelList`, from
`ChainExistence`. -/
structure IsLevelList [MeasurableSpace S] (𝔟 : CompactBase) (V : CellEnv d S) (c : ℝ) (N : ℕ)
    (F : Level d n S) (G : ℕ → Level d n S) : Prop where
  level : ∀ i ≤ N, IsLevel V c (G i)
  start : (G 0).U = 1
  step : ∀ i < N, IsReduction V 𝔟.compare (G i) (G (i + 1)) ∧
    (G (i + 1)).U ≤ F.U ^ (1 / (N : ℝ)) * (G i).U
  last : G N = F

end

end HDHC
