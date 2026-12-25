module

public import HDHC.Defs.Compact.Decay

/-!
# An earlier first time for d ≥ 4 -/

@[expose] public section


namespace HDHC

/-- C16b: `DEC(T₀, a)` for every `a < 1` with `T₀ = U S_U² U^{-δ/3}`. The solution is that of
`FirstDecay`, because solutions are unique up to constants by `StationaryCancellation`. -/
def EarlierDecay.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    4 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → β ≤ 3 → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    let δ := min (1 / 40) ((2 * β - 1) / 20)
    ∀ (s : WalkConst) (a : ℝ), 0 < a → a < 1 → ∃ (C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
      0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → HasDecay (F.walkEnv V m κ₀) K F.U
        (F.U * F.radius β e E K ^ 2 * F.U ^ (-(δ / 3))) a C₀ δ₁ cw

end HDHC
