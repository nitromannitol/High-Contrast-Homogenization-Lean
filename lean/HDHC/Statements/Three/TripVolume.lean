module

public import HDHC.Defs.Three.Tests

/-!
# The number of cells near good trips
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18b.2 and 3. `D⁺` is the enlargement by `(2K)^G S_U A_U B(0,1)` of the cells at distance at
most `ρ` from the cells of the path. On good trips it has at most `(2K)^C T^{(d+1)δ} H_t` cells.
For every cell `z` the sum over all starts, with the mass, of the probability that the trips are
good and `z ∈ D⁺` is at most this number times a bound `h` for the masses `m(P_{z'})` near `z`.
The exponent `G` is given before `C`. -/
def TripVolume.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (s : WalkConst) (c E M δ G : ℝ) (ρ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 1 ≤ c → E₀ e c ≤ E → 1 ≤ M →
    0 < δ → 0 ≤ G → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := (2 * K * F.U) ^ M
      let t₀ := F.U * r ^ 2
      let near : Contact d n → List (List (WalkStep (Fin d → ℤ) (Contact d n))) →
        Set (Fin d → ℤ) := fun y L => enlargeCells ((2 * K) ^ G • F.L β e E K)
          (latticeNbhd ρ (WalkPath.visited Prod.fst y L.flatten))
      ∀ t : ℝ, t₀ ≤ t → t ≤ T → ∀ Q : Finset (Fin d → ℤ),
        (Q : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid 0 ((2 * T ^ δ) • F.L β e E K)) →
        let good := WalkPath.IsGoodTrips Prod.fst (tripNumber T δ t t₀) Q
        let N := (2 * K) ^ C * T ^ ((d + 1) * δ) * F.visitVolume r t
        (∀ (y : Contact d n) L, good y L → (near y L).Finite ∧ ((near y L).ncard : ℝ) ≤ N) ∧
        ∀ side : Bool, ∀ᵐ x ∂V.law, ∀ (z : Fin d → ℤ) (h : ℝ),
          (∀ z' ∈ latticeBall z ((2 * K * T) ^ C), faceSum z' (m x) ≤ h) →
          ∑' y, ENNReal.ofReal (m x y) * ((F.sideEnv V m κ₀ side).walk t x).tripExpect t₀ y
              ({L | good y L ∧ z ∈ near y L}.indicator 1) ≤ ENNReal.ofReal (N * h)

end HDHC
