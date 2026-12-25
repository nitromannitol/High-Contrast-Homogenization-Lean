module

public import HDHC.Defs.Foundation

/-!
# From the bound on `Θ_L` to the bound on `L_σ`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- If `Θ_L - 1 ≤ B / L` for every odd `L`, with `B ≥ 1`, then `L_σ ≤ 3 B / σ` for `0 < σ ≤ 1`. The
law need not satisfy anything else. -/
def LengthBound.Stmt : Prop :=
  ∀ (d : ℕ) (P : Measure (CoeffSpace d)) (B : ℝ), 1 ≤ B →
    (∀ L : ℕ, Odd L → sampleContrast P L - 1 ≤ B / L) →
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 → sampleLength P σ ≤ ENNReal.ofReal (3 * B / σ)

end HDHC
