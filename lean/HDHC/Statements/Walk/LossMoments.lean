module

public import HDHC.Defs.Walk.Environment

/-!
# Removing weights at the price of a loss
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.16): the maximum of a power of the weights over a deterministic set of polynomially many
cells. (a) moments and tail; (b) the maximum can be removed from the mean of `Z ≥ 0`, up to a loss
and a remainder; (c) the contribution of an unlikely event. -/
def LossMoments.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (a b p₀ q δ : ℝ), 1 ≤ d → 1 ≤ a → 1 ≤ b → 1 < p₀ → 1 ≤ q → 0 < δ →
    ∃ c q' : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (T : ℝ) (A : Finset (Fin d → ℤ)), 1 ≤ T →
      (A.card : ℝ) ≤ (2 * K * T) ^ b →
      let Y : Sample d S → ℝ≥0∞ := fun x => A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a
      lqNorm q Y E.law ≤ lossFactor K T c δ ∧
      E.law {x | ENNReal.ofReal (T ^ δ) < Y x} ≤ ENNReal.ofReal ((2 * K) ^ c * T ^ (-q)) ∧
      ∀ (Z : Sample d S → ℝ≥0∞) (M : ℝ≥0∞), Measurable Z →
        lqNorm p₀ Z E.law ≤ ENNReal.ofReal ((2 * K * T) ^ b) * M →
        ∫⁻ x, Y x * Z x ∂E.law ≤
          lossFactor K T c δ * (∫⁻ x, Z x ∂E.law + ENNReal.ofReal (T ^ (-q)) * M) ∧
        ∀ G : Set (Sample d S), MeasurableSet G →
          E.law G ≤ ENNReal.ofReal ((2 * K) ^ b * T ^ (-q')) →
          ∫⁻ x in G, Y x * Z x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c * T ^ (-q)) * M

end HDHC
