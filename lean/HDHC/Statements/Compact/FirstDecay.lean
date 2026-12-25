module

public import HDHC.Defs.Compact.Decay

/-!
# DEC from Lemma 6.2
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- N8: Lemma 6.2 as the interface DEC, for both orientations, with every first time in `[1, 2]
(2K)^{20k} U^θ₀`. For `d ≥ 4` one may take `θ₀ = 3` and every `a < 1`; for `d = 3`, `θ₀ = 5` and
every `a < 1/2`. -/
def FirstDecay.Stmt : Prop :=
  ∀ (d : ℕ) (a : ℝ), 3 ≤ d → 0 < a → a < min 1 (((d : ℝ) - 2) / 2) →
    ∀ (s : WalkConst) (θ₀ : ℝ), ((d : ℝ) + 1) / (d - 2) < θ₀ → ∃ ks : ℝ, ∀ k : ℝ, ks ≤ k →
    ∃ (C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U → ∀ T₀ : ℝ,
      ((2 * K) ^ k) ^ (20 : ℝ) * U ^ θ₀ ≤ T₀ → T₀ ≤ 2 * (((2 * K) ^ k) ^ (20 : ℝ) * U ^ θ₀) →
        HasDecay E K U T₀ a C₀ δ₁ cw

end HDHC
