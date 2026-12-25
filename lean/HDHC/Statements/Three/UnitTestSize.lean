module

public import HDHC.Defs.Three.FirstSize

/-!
# The size of a unit test
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC19b: a unit test at the length `S_U` is measurable and `(e V_r / V_S)^{1/2}`-tame, `V_r /
V_S = (t / T_*)^{d/2}`. The loss profile depends on the parameters only. -/
def UnitTestSize.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ s : WalkConst, ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool)
      (χ : Vec d → ℝ) (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b →
      let r := F.radius β e E K
      let T := F.timeBound K M
      let W := F.sideEnv V m κ₀ side
      ∀ x₀ p : Vec d,
        Measurable (W.observe F.U p t (F.unitTest r χ x₀ b)) ∧ HasLossProfile prof K T
          (fun x => ENNReal.ofReal |W.observe F.U p t (F.unitTest r χ x₀ b) x|)
          (ENNReal.ofReal (√(F.slopeSq p * (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ)))) V.law


end HDHC
