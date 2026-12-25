module

public import HDHC.Statements.Exterior.SampleRegularity
public import HDHC.Proofs.Exterior.FamilyMeasurable
import HDHC.Proofs.Three.Samples

/-!
# The quantities of Section 10 are measurable

Proof of `SampleRegularity.Stmt`: the value, the voltage, the costs and the energies of the sample,
setup of Sections 10 and 11. The statements of the text use them under the expectation without
comment.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

open ExtE in
theorem SampleRegularity.proof : SampleRegularity.Stmt := by
  intro q _ n S _ _ D h
  have hF := h.level.massLevel.level
  have hfield : ∀ z a b, Measurable fun x : Sample 4 S => D.env.field x z a b := by
    intro z a b
    have hnet : ∀ i j, Measurable fun x : Sample 4 S => D.F.net (x z) i j := fun i j =>
      (hF.measurable_net i j).comp (measurable_pi_apply z)
    unfold ThinData.env
    cases D.side
    · exact (hnet a b).const_mul _
    · exact (hnet b a).const_mul _
  have hmass : ∀ y, Measurable fun x => D.env.mass x y := by
    intro y
    unfold ThinData.env
    cases D.side
    · exact h.level.massLevel.environment.measurable_mass y
    · exact h.level.massLevel.environment.measurable_mass y
  have hcost : D.env.rateBound = D.κ₀ ∧ D.env.mass = D.m := by
    unfold ThinData.env
    cases D.side <;> exact ⟨rfl, rfl⟩
  have hvolt : ∀ y, Measurable fun x => D.volt x y := fun y =>
    measurable_family_resolvent hfield hmass D.env.rateBound D.t
      (g := fun _ => D.datum) (fun _ => measurable_const) y
  have hm : ∀ y, Measurable fun x => D.m x y := fun y => by
    have := hmass y
    rwa [hcost.2] at this
  refine ⟨?_, hvolt, fun z => ?_, fun k z => ?_⟩
  · -- the value
    have hkernel : IsKernel 0 D.χ :=
      ⟨h.kernel.contDiff, h.kernel.hasCompactSupport, h.kernel.support,
        fun k hk => h.kernel.deriv_le k (hk.trans (Nat.zero_le _))⟩
    -- the weight has a finite support
    have hsupp : ∃ F : Finset (Fin 4 → ℤ), ∀ z ∉ F, D.slopes z = 0 ∧ D.loads z = 0 := by
      have hzero : ∀ z, sampleWeight D.χ (D.l • D.W.A) D.x₀ z = 0 →
          D.slopes z = 0 ∧ D.loads z = 0 := fun z hz => by
        simp only [ThinData.slopes, ThinData.loads, hz, zero_smul, and_self]
      by_cases hdet : (D.l • D.W.A).det = 0
      · refine ⟨∅, fun z _ => hzero z ?_⟩
        simp [sampleWeight, hdet]
      have hpos : (D.l • D.W.A).PosDef := by
        have hW : D.W.A.PosSemidef := psdSqrt_posSemidef D.W.M
        have hl : 0 ≤ D.l := by
          refine le_trans ?_ h.radius_le
          have h2K : (0 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K _)
            (Real.rpow_nonneg (zero_le_one.trans h.lower.one_le) _))
            (Real.rpow_nonneg (norm_nonneg _) _)
        exact (hW.smul hl).posDef_iff_det_ne_zero.2 hdet
      obtain ⟨lo, hi, hbox⟩ := exists_box_sampleWeight hkernel hpos D.x₀
      exact ⟨Finset.Icc lo hi, fun z hz => hzero z (hbox z (by simpa using hz))⟩
    obtain ⟨F, hF0⟩ := hsupp
    exact measurable_family_fluxValue hfield D.F.U F hF0 hvolt
  · exact measurable_family_cost hfield hm D.κ₀ D.F.U D.t _ z
  · exact measurable_family_datumEnergy (A := fun x => D.env.field x) (m := D.m) hfield hm D.t
      (u := D.volt) (f₀ := fun _ => D.datum) (s := fun _ => D.datumSize k) hvolt
      (fun _ => measurable_const) (fun _ => measurable_const) z

end HDHC
