module

public import HDHC.Defs.Three.Tests

/-!
# Exit of the walk from ellipsoids
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18a, for every `d ≥ 3` and both orientations: the probability that the walk leaves the
ellipsoid `x + T^δ (t/U)^{1/2} A_U B(0,1)` in one lifetime of mean `t`, summed over the starts `x`
in one cell with the mass, is smaller than any power of `T = (2KU)^M`. -/
def EllipsoidExit.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ (s : WalkConst) (c E M δ w₀ : ℝ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 0 < δ → 0 < w₀ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let T := (2 * K * F.U) ^ M
      ∀ t : ℝ, F.U * F.radius β e E K ^ 2 ≤ t → t ≤ T → ∀ side : Bool,
        ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (m x (0, a)) *
            ((F.sideEnv V m κ₀ side).walk t x).prob (0, a)
              {l | ∃ y ∈ WalkPath.positions (0, a) l, Contact.point y ∉
                ellipsoid (Contact.point (0, a)) ((T ^ δ * √(t / F.U)) • F.A)} ∂V.law ≤
          ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀))

end HDHC
