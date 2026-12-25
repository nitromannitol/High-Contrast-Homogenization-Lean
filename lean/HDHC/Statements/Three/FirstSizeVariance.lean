module

public import HDHC.Defs.Three.FirstSize

/-!
# The variance of a unit test at the first size
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC19: `Var F ≲_T e (H_l / V_S + (√U / l) V_r / V_S)`, `V_r / V_S = (t / T_*)^{d/2}`, for a
unit test at the length `S_U`, if `e_t ≤ (2K)^{Ce} e` and `HIT(l, t; H_l)` holds for the reversed
walk. -/
def FirstSizeVariance.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ (s : WalkConst) (Ce : ℝ) (prof : ℝ → ℝ → ℝ) (δ : ℝ), 0 < δ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool)
      (χ : Vec d → ℝ) (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b →
      let r := F.radius β e E K
      let T := F.timeBound K M
      let W := F.sideEnv V m κ₀ side
      ∀ (l : ℕ) (H : ℝ), 2 ≤ l → (l : ℝ) ≤ T → 1 ≤ H →
        HasHitBound W.transpose K T t l (s.k + 2) prof H → ∀ x₀ p : Vec d,
        W.slopeEnergy p t ≤ ENNReal.ofReal ((2 * K) ^ Ce * F.slopeSq p) →
          evariance (W.observe F.U p t (F.unitTest r χ x₀ b)) V.law ≤
            lossFactor K T C δ * ENNReal.ofReal (F.slopeSq p * (H / (r ^ d * F.A.det) +
              √F.U / l * (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ)))


end HDHC
