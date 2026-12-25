module

public import HDHC.Defs.Three.FirstSize

/-!
# The variance of unit tests at finite time
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18d(2): `Var F_b ≲_T (e e_t)^{1/2} H_t / V_l` for a unit test at a length `S_U ≤ l ≤ T` with
`U l² ≤ t`. The proof uses `MarkPairing`, so the record contains the cells of the jumps. -/
def UnitTestVariance.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ (s : WalkConst) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool)
      (χ : Vec d → ℝ) (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b →
      let r := F.radius β e E K
      let T := F.timeBound K M
      ∀ l : ℝ, r ≤ l → l ≤ T → F.U * l ^ 2 ≤ t → ∀ x₀ p : Vec d,
        let W := F.sideEnv V m κ₀ side
        evariance (W.observe F.U p t (F.unitTest l χ x₀ b)) V.law ≤
          lossFactor K T C δ * ENNReal.ofReal (F.visitVolume r t / (l ^ d * F.A.det)) *
            (ENNReal.ofReal (F.slopeSq p) * W.slopeEnergy p t) ^ (1 / 2 : ℝ)


end HDHC
