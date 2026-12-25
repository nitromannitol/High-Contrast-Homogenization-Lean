module

public import HDHC.Proofs.Closing.Large
public import HDHC.Proofs.Closing.Three

/-!
# The upper bound for `d ≥ 5`

Theorem `r:1.1`, for the dimensions `d ≥ 5`. The proof uses Sections 2-9 of the paper and not
Sections 10 and 11, which are needed only for `d = 4`. The statement is that of
`UpperBoundHigh.Stmt` with `5 ≤ d` in place of `4 ≤ d`.
-/

public section

open MeasureTheory

namespace HDHC

/-- Proposition 2.3 for `d ≥ 5`. -/
theorem surfaceEstimate_five {d : ℕ} (hd : 5 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    SurfaceEstimate d γ 1 :=
  surfaceEstimate_of_five CubeMeasurable.proof CubeWellPosed.proof StartSolutions.proof
    LevelEnvironment.proof ShapeAxioms.proof CompactFour.proof TailFour.proof OneLevelCube.proof
    LargeLevels.proof SurfaceLevels.proof ChainExistence.proof VolumeBoundHigh.proof hd hγ hγ1

/-- Theorem `r:1.1` for `d ≥ 5`: `Θ_L - 1 ≤ C Π / L` and `L_σ ≤ C Π / σ` with
`C(d, γ, K) ≤ (2K)^{C₀(d, γ)}`. -/
theorem upperBound_five :
    ∀ d : ℕ, 5 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K →
        ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
          ∀ (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
            SatisfiesP123 P E₀ γ K Ψ S →
              (∀ L : ℕ, Odd L →
                HasFiniteResponse P (centeredCube d L).toSet ∧
                  sampleContrast P L - 1 ≤ C * referenceContrast E₀ / L) ∧
              ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
                sampleLength P σ ≤ ENNReal.ofReal (C * referenceContrast E₀ / σ) := by
  intro d hd γ h0 h1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀⟩ := SurfaceToContrast.proof d γ 1 h0 h1 le_rfl (surfaceEstimate_five hd h0 h1)
  refine ⟨max C₀ 0 + 2, fun K hK => ?_⟩
  obtain ⟨C, _, hC, hB⟩ := hC₀ K hK
  refine ⟨3 * max C 1, by positivity, three_mul_max_le hK hC, fun P E₀ Ψ S hP => ?_⟩
  have := upperBound_of_contrastBound FiniteResponse.proof LengthBound.proof
    ReferenceContrastGeOne.proof (p := 1) zero_le_one hP (hB P E₀ Ψ S hP)
  simpa only [Real.rpow_one] using this

end HDHC
