module

public import HDHC.Defs.Assumptions

/-!
# The moments of the random scale

(2.1)-mom (c), where the exponent `γ a` replaces `a`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- For every `n > 0` there is `C₀(n)` such that, with `H(𝐚) = 3 max(1, 𝓢(𝐚))`, the power `H^n` is
integrable and `𝔼 H^n ≤ (2K)^{C₀}`. This uses (P3) only. Under (P1) the same holds for the scale
`𝓢(𝐚(· + z))` of the cell at `z`. The constant is chosen before `K`, the dimension, `γ` and the
law. -/
def ScaleMoments.Stmt : Prop :=
  ∀ n : ℝ, 0 < n → ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∀ (d : ℕ) (P : Measure (CoeffSpace d))
    (E₀ : BlockMat d) (γ : ℝ) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ), IsProbabilityMeasure P →
      CoarseEllipticity P E₀ γ K Ψ S →
        (Integrable (fun a => (3 * max 1 (S a)) ^ n) P ∧
          ∫ a, (3 * max 1 (S a)) ^ n ∂P ≤ (2 * K) ^ C₀) ∧
        (IsStationaryLaw P → ∀ z : Fin d → ℤ,
          Integrable (fun a => (3 * max 1 (S (translateCoeff z a))) ^ n) P ∧
            ∫ a, (3 * max 1 (S (translateCoeff z a))) ^ n ∂P ≤ (2 * K) ^ C₀)

end HDHC
