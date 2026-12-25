module

public import HDHC.Defs.Foundation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The moments of the weights `H_C`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- For every moment `n > 0` there is `C₀(n, γ)` with `𝔼 H_C^n ≤ (2K)^{C₀}` for every unit cell. The
constant is chosen before the dimension, `K`, the law and the other data of (P3). In particular all
weights are finite almost surely. -/
def CellWeightMoments.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ n : ℝ, 0 < n →
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d))
      (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ), SatisfiesP123 P E₀ γ K Ψ S →
        (∀ z : Fin d → ℤ,
          ∫⁻ a, cellWeight E₀ γ (unitCell z) a ^ n ∂P ≤ ENNReal.ofReal ((2 * K) ^ C₀)) ∧
        ∀ᵐ a ∂P, ∀ z : Fin d → ℤ, cellWeight E₀ γ (unitCell z) a < ⊤

end HDHC
