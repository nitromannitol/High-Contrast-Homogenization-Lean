import HDHCAudit.Solution.Transfer
import HDHC.Proofs.Closing.RandomScale

/-!
# Solution: the upper bound in dimensions four and higher

The statement is the one of `HDHCAudit/Challenge/UpperBoundHigh.lean`. It follows from
`HDHC.RandomScale.upperBoundHigh` of `../lean`, applied to the field of classes.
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
  obtain ⟨C₀, h⟩ := HDHC.RandomScale.upperBoundHigh.{u} d hd γ hγ hγ1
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
