module

public import HDHC.Defs.Three.Tests

/-!
# The region of good trips
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18b, the diameter. Good trips from a cell in the ball of radius `T^{M'}` about `z₀` stay,
with the cells at distance at most `ρ`, in the ball of radius `T^{M₀}`. The number `M₀` does not
depend on any enlargement by ellipsoids: it is chosen before AC17 is applied with `M₀` in place of
`M'`. -/
def TripRegion.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (c E M M' δ : ℝ) (ρ : ℕ), 3 ≤ d →
    2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' →
    0 < δ → ∃ M₀ : ℝ, M' ≤ M₀ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      let T := (2 * K * F.U) ^ M
      let t₀ := F.U * F.radius β e E K ^ 2
      ∀ t : ℝ, t₀ ≤ t → t ≤ T → ∀ Q : Finset (Fin d → ℤ),
        (Q : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid 0 ((2 * T ^ δ) • F.L β e E K)) →
        ∀ (z₀ : Fin d → ℤ) (y : Contact d n) (L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))),
          y.1 ∈ latticeBall z₀ (T ^ M') →
          WalkPath.IsGoodTrips Prod.fst (tripNumber T δ t t₀) Q y L →
          latticeNbhd ρ (WalkPath.visited Prod.fst y L.flatten) ⊆ latticeBall z₀ (T ^ M₀)

end HDHC
