import HDHCAudit.Solution.Transfer
import HDHC.Proofs.Closing.RandomScale

/-!
# Solution: the upper bound in three dimensions

The statement is the one of `HDHCAudit/Challenge/UpperBoundThree.lean`. It follows from
`HDHC.RandomScale.upperBoundThree` of `../lean`, applied to the field of classes.
`Assumptions.randomScaleAssumptions` shows that the statement covers a scale that is a function of
the sample.
-/

open MeasureTheory

namespace HDHCAudit

universe u

/-- A law on the samples with a scale that is a function of the sample is a case of a field and a
scale on a probability space: the space is that of the samples and the field is the identity. -/
theorem Assumptions.randomScaleAssumptions {d : ℕ} {P : Measure (Sample d)} {E₀ : BlockMat d}
    {γ K : ℝ} {Ψ : ℝ → ℝ} {S : Sample d → ℝ} (h : Assumptions P E₀ γ K Ψ S) :
    RandomScaleAssumptions P id E₀ γ K Ψ S where
  isProbability := h.isProbability
  measurable_field := measurable_id
  stationary := by simpa only [Measure.map_id] using h.stationary
  independent := by simpa only [Measure.map_id] using h.independent
  posDef := h.posDef
  gamma_nonneg := h.gamma_nonneg
  gamma_lt_one := h.gamma_lt_one
  one_lt_K := h.one_lt_K
  monotone := h.monotone
  one_le := h.one_le
  growth := h.growth
  measurable_scale := h.measurable_scale
  scale_nonneg := h.scale_nonneg
  tail := h.tail
  ellipticity := h.ellipticity

theorem upperBoundThree (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∃ C : ℝ, C ≤ (2 * K) ^ C₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Sample 3) (E₀ : BlockMat 3)
        (Ψ : ℝ → ℝ) (S : Ω → ℝ),
        RandomScaleAssumptions P a E₀ γ K Ψ S →
          HasUpperBounds (P.map a) (C * refContrast E₀ ^ (1 + ε)) := by
  obtain ⟨C₀, h⟩ := HDHC.RandomScale.upperBoundThree.{u} ε hε γ hγ hγ1
  refine ⟨C₀, fun K hK => ?_⟩
  obtain ⟨C, -, hC₀, hC⟩ := h K hK
  refine ⟨C, hC₀, fun {Ω} _ P a E₀ Ψ S hA => ?_⟩
  obtain ⟨hbound, hlength⟩ := hC P _ (ofMat E₀) Ψ S hA.randomScaleP123
  have hmap : P.map (fun ω => Sample.toCoeff (a ω)) = (P.map a).map Sample.toCoeff :=
    (Measure.map_map measurable_toCoeff hA.measurable_field).symm
  rw [hmap] at hbound hlength
  rw [refContrast_eq hA.posDef]
  exact hasUpperBounds_of_map hbound hlength

end HDHCAudit
