import HDHCAudit.Vocabulary

/-!
# Challenge: the lower bound

Theorem `r:1.2` of the paper. A deterministic law of period one is the Dirac mass at a sample that
is unchanged by all integer translations. `ϖ` is the reference contrast `Π` of the paper. The
function `Ψ` in the assumptions is only asked to be nondecreasing.
-/

open MeasureTheory

namespace HDHCAudit

-- The sigma-algebra on samples is still the one of the vocabulary in an importing file.
example (d : ℕ) : (inferInstance : MeasurableSpace (Sample d)) = restrictionSigma Set.univ := rfl

theorem lowerBound (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (K : ℝ) (hK : 1 < K)
    (ϖ : ℝ) (hϖ : 3 ≤ ϖ) :
    ∃ (a : Sample d) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : Sample d → ℝ),
      (∀ z : Fin d → ℤ, translate z a = a) ∧
      Assumptions (Measure.dirac a) E₀ γ K Ψ S ∧
      refContrast E₀ = ϖ ∧
      ∀ L : ℕ, Odd L → IsFiniteMean (Measure.dirac a) L ∧
        ϖ / (128 * L) ≤ sampleContrast (Measure.dirac a) L - 1 := by
  sorry

end HDHCAudit
