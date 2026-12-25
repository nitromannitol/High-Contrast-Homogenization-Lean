import HDHCAudit.Solution.Transfer
import HDHCPlane.Proofs.RandomScale

/-!
# Solution: the upper bound in the plane

The statement is the one of `HDHCAudit/Challenge/UpperBoundPlane.lean`. It follows from
`HDHC.RandomScale.upperBoundPlane` of `../plane`, applied to the field of classes.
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
  obtain ⟨p, hp, h⟩ := HDHC.RandomScale.upperBoundPlane.{u} γ hγ hγ1
  refine ⟨p, hp, fun K hK => ?_⟩
  obtain ⟨C, -, hC⟩ := h K hK
  refine ⟨C, fun {Ω} _ P a E₀ Ψ S hA => ?_⟩
  obtain ⟨hbound, hlength⟩ := hC P _ (ofMat E₀) Ψ S hA.randomScaleP123
  have hmap : P.map (fun ω => Sample.toCoeff (a ω)) = (P.map a).map Sample.toCoeff :=
    (Measure.map_map measurable_toCoeff hA.measurable_field).symm
  rw [hmap] at hbound hlength
  rw [refContrast_eq hA.posDef]
  exact hasUpperBounds_of_map hbound hlength

end HDHCAudit
