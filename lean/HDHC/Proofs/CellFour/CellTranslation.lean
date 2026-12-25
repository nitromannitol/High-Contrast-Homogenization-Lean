module

public import HDHC.Proofs.Foundation.CellWeightLocal
public import HDHC.Defs.SanityField
public import HDHC.Statements.CellFour.CellTranslation

/-!
# The bound (2.1) and the σ-field of a translated cell
-/

public section

open MeasureTheory Homogenization

namespace HDHC

theorem CellTranslation.proof : CellTranslation.Stmt := by
  intro d z
  have hz : (unitCell (0 : Fin d → ℤ)).affineImage (intVec z) 1 = unitCell z := by
    ext i <;> simp [unitCell, Cube.affineImage, intVec]
  refine ⟨fun γ ρ H a h Q' hQ' b => ?_, ?_⟩
  · have h1 := hQ'.affineImage (intVec z) 1
    rw [hz] at h1
    have h2 := h _ h1 b
    rw [responseMatrix_translateCoeff]
    simpa [Cube.affineImage] using h2
  · refine @measurable_generateFrom _ _ (coeffSigma d (unitCell z).toSet) _ _ ?_
    rintro _ ⟨e, e', φ, hφ, t, ht, rfl⟩
    have h1 : translateCoeff z ⁻¹' (coeffPairing e e' φ ⁻¹' t) =
        coeffPairing e e' (fun y => φ (y - intVec z)) ⁻¹' t := by
      ext a
      simp only [Set.mem_preimage, coeffPairing_translateCoeff]
    rw [h1]
    refine MeasurableSpace.measurableSet_generateFrom ⟨e, e', _, ⟨?_, ?_, ?_⟩, t, ht, rfl⟩
    · exact hφ.contDiff.comp (contDiff_id.sub contDiff_const)
    · exact hφ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (intVec z))
    · have h2 : tsupport (fun y => φ (y - intVec z)) ⊆
          (Homeomorph.subRight (intVec z)) ⁻¹' tsupport φ := by
        have := tsupport_comp_eq_preimage φ (Homeomorph.subRight (intVec z))
        exact this.le
      refine h2.trans fun x hx => ?_
      have h3 := hφ.tsupport_subset hx
      rw [← hz, Cube.translate_toSet, mem_translateSet_iff_sub_mem]
      exact h3

end HDHC
