module

public import HDHC.Defs.Three.Tests

/-!
# The exceptional trips
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18b.1. One lifetime of mean `t` is a geometric number of trips of mean `T_* = U S_U²`. The
trips are good if there are at most `n_* = ⌊1 + T^δ t / T_*⌋` of them and each one visits only
cells in (cell of its start) + `Q`, `Q` the cells meeting `2 T^δ S_U A_U B(0,1)`. Summed over the
starts in a box of side at most `T^{M'}`, the probability of the other paths is smaller than any
power of `T`. It follows from `EllipsoidExit` at the time `T_*` and `WalkTrips`. -/
def TripExit.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ (s : WalkConst) (c E M M' δ w₀ : ℝ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' → 0 < δ → 0 < w₀ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let T := (2 * K * F.U) ^ M
      let t₀ := F.U * F.radius β e E K ^ 2
      ∀ t : ℝ, t₀ ≤ t → t ≤ T → ∀ (side : Bool) (Q : Finset (Fin d → ℤ)),
        (Q : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid 0 ((2 * T ^ δ) • F.L β e E K)) →
        ∀ lo hi : Fin d → ℤ, (∀ i, (hi i : ℝ) - lo i + 1 ≤ T ^ M') →
        ∑ z ∈ Finset.Icc lo hi, ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (m x (z, a)) *
            ((F.sideEnv V m κ₀ side).walk t x).tripExpect t₀ (z, a)
              ({L | ¬ WalkPath.IsGoodTrips Prod.fst (tripNumber T δ t t₀) Q (z, a) L}.indicator 1)
            ∂V.law ≤
          ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀))

end HDHC
