import HDHCAudit.RandomScale

/-!
# Challenge: the upper bound in the plane

Theorem `t:plane` of the paper, for a random field and a random scale on any probability space
(`HDHCAudit/RandomScale.lean`); the bounds are for the law of the field. The exponent `p` depends on
`γ` only and `C` on `γ` and `K` only: both are chosen before the probability space, the field, `E₀`,
`Ψ` and the random scale.
-/

open MeasureTheory

namespace HDHCAudit

universe u

theorem upperBoundPlane (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ K : ℝ, 1 < K → ∃ C : ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Sample 2) (E₀ : BlockMat 2)
        (Ψ : ℝ → ℝ) (S : Ω → ℝ),
        RandomScaleAssumptions P a E₀ γ K Ψ S →
          HasUpperBounds (P.map a) (C * refContrast E₀ ^ p) := by
  sorry

end HDHCAudit
