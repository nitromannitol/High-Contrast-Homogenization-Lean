module

public import HDHC.Defs.Three.FirstSize

/-!
# The variance of mass averages at finite time
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18d(1): `Var F_m ≲_T e_t t Σ r_z² H_t`, `H_t = V_S t / T_*`, for `T_* ≤ t ≤ T` and data in a
box of side at most `T`. Compared with (6.4) the factor `√U t` is replaced by `H_t`. -/
def MassTestVariance.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ (s : WalkConst) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := F.timeBound K M
      ∀ t : ℝ, F.U * r ^ 2 ≤ t → t ≤ T → ∀ (a : (Fin d → ℤ) → ℝ) (lo hi : Fin d → ℤ),
        (∀ i, (hi i : ℝ) - lo i + 1 ≤ T) → (∀ z ∉ Finset.Icc lo hi, a z = 0) →
        ∀ (side : Bool) (p : Vec d),
        let W := F.sideEnv V m κ₀ side
        evariance (W.massAverage p t a) V.law ≤
          lossFactor K T C δ * ENNReal.ofReal
            (t * (∑ z ∈ Finset.Icc lo hi, a z ^ 2) * F.visitVolume r t) * W.slopeEnergy p t


end HDHC
