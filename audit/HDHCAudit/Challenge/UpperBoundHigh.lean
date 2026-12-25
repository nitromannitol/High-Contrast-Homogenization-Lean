import HDHCAudit.RandomScale

/-!
# Challenge: the upper bound in dimensions four and higher

Theorem `r:1.1` of the paper, for a random field and a random scale on any probability space
(`HDHCAudit/RandomScale.lean`); the bounds are for the law of the field. The constant `C₀` depends on
`d` and `γ` only, and `C` on `d`, `γ` and `K` only: it is chosen before the probability space, the
field, `E₀`, `Ψ` and the random scale.
-/

open MeasureTheory

namespace HDHCAudit

universe u

theorem upperBoundHigh (d : ℕ) (hd : 4 ≤ d) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∃ C : ℝ, C ≤ (2 * K) ^ C₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Sample d) (E₀ : BlockMat d)
        (Ψ : ℝ → ℝ) (S : Ω → ℝ),
        RandomScaleAssumptions P a E₀ γ K Ψ S →
          HasUpperBounds (P.map a) (C * refContrast E₀) := by
  sorry

end HDHCAudit
