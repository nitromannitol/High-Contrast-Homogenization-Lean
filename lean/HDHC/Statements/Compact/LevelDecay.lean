module

public import HDHC.Defs.Compact.Decay

/-!
# Every level has a mass and the decay DEC
-/

@[expose] public section

namespace HDHC

/-- Every level of the class `c` has a mass with which `DEC(T₀, a)` holds, for the first time
`T₀ = (2K)^k U^θ₀`. All constants are chosen before `K` and the level. -/
def HasLevelDecay (d : ℕ) (𝔟 : CompactBase) (c a θ₀ : ℝ) : Prop :=
  ∃ (s : WalkConst) (k C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 ≤ k ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ ∧
        HasDecay (F.walkEnv V m κ₀) K F.U ((2 * K) ^ k * F.U ^ θ₀) a C₀ δ₁ cw

/-- N4 and N8 together. For `d ≥ 4` one may take `θ₀ = 3` and every `a < 1`; for `d = 3`, `θ₀ = 5`
and every `a < 1/2`. -/
def LevelDecay.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c a θ₀ : ℝ), 3 ≤ d → 1 ≤ c → 0 < a →
    a < min 1 (((d : ℝ) - 2) / 2) → ((d : ℝ) + 1) / (d - 2) < θ₀ → HasLevelDecay d 𝔟 c a θ₀

end HDHC
