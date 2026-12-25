module

public import HDHC.Proofs.Walk.InterpolationBounds.Facts
public import HDHC.Statements.Walk.InterpolationBounds
public import HDHC.Statements.Walk.AreaOscillation

/-!
# `InterpolationBounds.Stmt`: the interpolation of a voltage

The oscillation bound (5.6)-area is used as a hypothesis, `AreaOscillation.Stmt`; the other clauses
are unconditional (`InterpolationBounds/Facts.lean`).
-/

public section

open Matrix

namespace HDHC

theorem InterpolationBounds.proof_of (hA : AreaOscillation.Stmt) : InterpolationBounds.Stmt := by
  intro d hd
  refine ⟨Interp.cutoffLip d, fun n p y e => Interp.interp_affine hd p y e, fun O y => ?_,
    fun n m v hm z y hy => ?_, fun c₁ hc₁ => ?_⟩
  · exact ⟨(Interp.cellCutoff_mem O y).1, (Interp.cellCutoff_mem O y).2,
      fun z hz => ⟨Interp.cellCutoff_eq_one hz, Interp.cellCutoff_eq_zero hz⟩,
      Interp.cellCutoff_lip O y⟩
  · exact (Interp.abs_interp_le_massNorm hd hm hy).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Interp.one_le_cutoffLip hd))
  obtain ⟨cA, hcA, hosc⟩ := hA d 4 c₁ hd hc₁
  have hK := Interp.one_le_cutoffLip hd
  have hcc : cA ≤ Interp.cutoffLip d * cA :=
    le_mul_of_one_le_left (zero_le_one.trans hcA) hK
  refine ⟨Interp.cutoffLip d * cA, hcA.trans hcc, fun n U κ₀ A H hf v z h hW => ?_⟩
  intro b e
  have hh : 1 ≤ h := (hf.one_le_H z).trans (hW z (Interp.self_mem_latticeBox 2 z))
  have hU : 0 ≤ U := zero_le_one.trans hf.one_le_U
  set S := ∑ z' ∈ latticeBox 2 z, cellE A z' v with hS
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun z' _ => (hf.regular z').isNetwork.energy_nonneg _
  set M := √(cA * h ^ cA * U * S) with hM
  have hbox : ∀ w ∈ latticeBox 2 z, √(areaNormSq fun a => cellVolt v w a - b) ≤ M := by
    intro w hw
    refine Real.sqrt_le_sqrt ?_
    refine le_trans (Finset.single_le_sum
      (f := fun w => areaNormSq fun a => cellVolt v w a - b)
      (fun _ _ => areaNormSq_nonneg _) hw) ?_
    refine hosc n U κ₀ A H hf (fun i => z i - 2) (fun i => z i + 2) (latticeBox 2 z)
      (fun i => by push_cast; omega) ⟨z, Interp.self_mem_latticeBox 2 z⟩ subset_rfl h
      (fun z' hz' => hW z' hz') v b (Or.inl rfl)
  have hmean : ∀ w ∈ latticeBox 2 z, |areaMean (cellVolt v w) - b| ≤ M := by
    intro w hw
    have h1 : areaMean (fun a => cellVolt v w a - b) = areaMean (cellVolt v w) - b := by
      rw [areaMean_sub, areaMean_const hd]
    have h2 := norm_areaMean_sq_le hd (fun a => cellVolt v w a - b)
    rw [h1, Real.norm_eq_abs] at h2
    exact (Real.le_sqrt (abs_nonneg _) (areaNormSq_nonneg _)).2 h2 |>.trans (hbox w hw)
  have hcorner : ∀ q ∈ Finset.Icc z (z + 1), |Interp.cornerVal v q - b| ≤ M := fun q hq =>
    Interp.abs_cornerVal_sub_le fun w hw =>
      hmean w (Interp.latticeBox_mono one_le_two z (Interp.mem_box_of_corner hq hw))
  have hMe : Interp.cutoffLip d * M ≤ e := by
    have h0 : 0 ≤ U * S := mul_nonneg hU hS0
    have h1 : M ≤ cA * h ^ (Interp.cutoffLip d * cA) * √(U * S) := by
      have h2 : 0 ≤ cA * h ^ cA := mul_nonneg (zero_le_one.trans hcA) (by positivity)
      rw [hM, mul_assoc (cA * h ^ cA) U S, Real.sqrt_mul h2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h3 : 1 ≤ cA * h ^ cA :=
        one_le_mul_of_one_le_of_one_le hcA (Real.one_le_rpow hh (zero_le_one.trans hcA))
      refine (Real.sqrt_le_left (zero_le_one.trans h3)).2
        (le_self_pow₀ h3 two_ne_zero) |>.trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh hcc)
        (zero_le_one.trans hcA)
    refine (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hK)).trans_eq ?_
    simp only [e, hS]; ring
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hMe' : M ≤ e := (le_mul_of_one_le_left hM0 hK).trans hMe
  refine ⟨fun y hy => ⟨(Interp.abs_cornerInterp_sub_le _ hy hcorner).trans hMe',
    fun y' hy' => ?_⟩, (hbox z (Interp.self_mem_latticeBox 2 z)).trans hMe'⟩
  refine (Interp.abs_cornerInterp_diff_le (Interp.cornerVal v) hy hy' hM0
    fun q hq => hcorner q (hq.elim id id)).trans ?_
  exact mul_le_mul_of_nonneg_right hMe (eucDist_nonneg _ _)

end HDHC
