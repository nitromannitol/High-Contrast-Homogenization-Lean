module

public import HDHC.Defs.Three.FirstSize

/-!
# The hitting bound for the boxes of a grid
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC19e: if `Λ_Z` is reached from `Λ_U` by `N` reductions, `S_Z ≤ (2K)^{C₁} l` and `√Z ≤ l`,
then for `1 ≤ t ≤ T` the property `HIT(l, t; H)` holds with `H = (2K)^C det A_Z (l^d + t l^{d-2} /
Z)`, for both orientations of the walk and every fixed neighborhood `ρ` of the box. The time `t`
may be smaller than `U S_Z²`. Inputs: `EquilibriumFunction`, `HittingBound`, `LowerLevelLoads`,
`UnitPriceBounds`, `MeanComparison`. -/
def GridHitting.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ (s : WalkConst) (N ρ : ℕ) (C₁ : ℝ), 0 ≤ C₁ →
    ∃ (C : ℝ) (prof : ℝ → ℝ → ℝ), 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F G : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsChainBelow V 𝔟.compare c N F G →
      ∀ (l : ℕ) (t : ℝ), 2 ≤ l → G.radius β e E K ≤ (2 * K) ^ C₁ * l → √G.U ≤ l → 1 ≤ t →
        t ≤ F.timeBound K M →
        let H := (2 * K) ^ C * G.A.det * ((l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / G.U)
        1 ≤ H ∧ ∀ side : Bool,
          HasHitBound (F.sideEnv V m κ₀ side) K (F.timeBound K M) t l ρ prof H


end HDHC
