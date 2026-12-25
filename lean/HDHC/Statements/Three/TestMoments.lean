module

public import HDHC.Defs.Three.Tests

/-!
# Moments of the tests

Used. Used in AC18c and AC18d.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- All moments of a test are at most `(2KT)^C (e_t B_F)^{1/2}`, `T = (2KU)^M`. The bound is crude;
it is used on events of small probability. -/
def TestMoments.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (h : ℕ) (s : WalkConst) (c E M q : ℝ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 1 ≤ c → E₀ e c ≤ E → 1 ≤ M →
    1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := (2 * K * F.U) ^ M
      ∀ t : ℝ, F.U * r ^ 2 ≤ t → t ≤ T → ∀ (side : Bool) (o : Observation d) (B : ℝ),
        F.IsTest side h r T t o B → ∀ p : Vec d,
        let W := F.sideEnv V m κ₀ side
        lqNorm q (fun x => ENNReal.ofReal |W.observe F.U p t o x|) V.law ≤
          ENNReal.ofReal ((2 * K * T) ^ C) *
            (W.slopeEnergy p t * ENNReal.ofReal B) ^ (1 / 2 : ℝ)

end HDHC
