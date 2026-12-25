module

public import HDHC.Defs.Compact.Decay

/-!
# First moment in the starting case
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- C12. The exponent `G` of the support factor depends on `d` only. The radius is `r = S_U
U^{-b₀}`, `β ≥ s + 1/2 + b₀`, and `FLAT(s)` and DEC are hypotheses. -/
def StartFirstMoment.Stmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ G : ℝ, 0 ≤ G ∧ ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e s b₀ c E : ℝ),
    IsThreshold d 𝔟 E₀ → IsShape β e → 1 / 2 ≤ s → 0 < b₀ → s + 1 / 2 + b₀ ≤ β → 1 ≤ c →
    E₀ e c ≤ E → HasFlat d 𝔟 s c →
    ∀ (s' : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s' K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d),
        let r := F.radius β e E K * F.U ^ (-b₀)
        IsCutoff (r • F.A) x₀ 2 θ →
        ∫⁻ x, localMin F x r x₀ θ b ((2 * K) ^ G) ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.form b)

end HDHC
