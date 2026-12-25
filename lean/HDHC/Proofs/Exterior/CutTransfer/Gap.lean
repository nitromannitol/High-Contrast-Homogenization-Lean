module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Defs.Exterior.ThinBox
import HDHC.Proofs.Exterior.CutExists.Flat
import HDHC.Proofs.Exterior.CutTransfer.OneField
import HDHC.Proofs.Three.LongRecord.Inputs
import HDHC.Proofs.Walk.AreaOscillation
import HDHC.Proofs.Walk.ChangeEstimate.Terms
import HDHC.Proofs.Walk.ConstantMono

/-!
# The transfer against the identity on the faces of a cell

Helper for node E45; Lemma `E45`, part (a), the current of the observation. Where the cutoff is not
zero the new field is at level one after multiplication by `√U`. So (6.8) at level one bounds
`transfer O b - b` in the area norm with the factor `U^{1/4}`, where the level `U` gives `U^{1/2}`.
-/

public section

open MeasureTheory

namespace HDHC.ExtG

/-- The area sum of `|transfer O b - b|` over the faces of a cell, for the field of a cut. The
quantifiers are those of `CutTransfer.Stmt`; `1 ≤ c` is not needed. -/
theorem exists_gap_bound (q : ThinConst) (hq : q.IsValid) (c : ℝ) (k' : ℕ) :
    ∃ (R₁ ρ : ℕ) (B : ℝ), 1 ≤ B ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → ∀ C : ThinCut D, R₁ ≤ C.r₁ → IsCut c k' C →
          ∀ᵐ x ∂D.V.law, ∀ (b : Contact 4 n → ℝ) (z : Fin 4 → ℤ) (h : ℝ),
            (∀ z' ∈ latticeBox ρ z, D.V.weight (x z') ≤ h) →
            ∑ i : FacePlace 4 n, contactArea 4 n *
                |transfer (latticeNbhd k' (D.gaps C.lam C.r₀)) b (z, i) - b (z, i)| ≤
              B * h ^ B * D.F.U ^ (1 / 4 : ℝ) *
                √(∑ z' ∈ latticeBox ρ z, cellE (C.field (C.restrict x)) z' b) := by
  obtain ⟨cp, hcp, hpair⟩ := exists_levelOnePair q hq
  obtain ⟨cf, hcf, hflat⟩ := exists_flat_regular 4 (by norm_num)
  set c₀ : ℝ := max cp cf with hc₀
  have h3 : cp ≤ c₀ := le_max_left _ _
  have h4 : cf ≤ c₀ := le_max_right _ _
  obtain ⟨_, _, _, _, hI⟩ := InterpolationBounds.proof_of AreaOscillation.proof 4 (by norm_num)
  obtain ⟨cI, hcI, hI⟩ := hI c₀ (hcp.trans h3)
  have hcI0 : 0 ≤ cI := zero_le_one.trans hcI
  refine ⟨k' + 3, 2, 16 * cI, by linarith only [hcI], ?_⟩
  intro n S _ _ D hD C hR hcut
  have hU1 : 1 ≤ D.F.U := hD.level.massLevel.level.one_le
  have hU0 : 0 ≤ D.F.U := zero_le_one.trans hU1
  have hE : D.env.IsEnvironment q.s D.K D.F.U :=
    LongRecord.isEnvironment_sideEnv hD.level.massLevel.environment D.side
  have hlaw : D.env.law = D.V.law := by
    rw [ThinData.env]; cases D.side <;> rfl
  have hw : ∀ x : Sample 4 S, D.env.weights x = fun z => D.V.weight (x z) := fun x => by
    rw [ThinData.env]; cases D.side <;> rfl
  have a1 := hE.isNetworkField
  rw [hlaw] at a1
  have hres : Measurable C.restrict := Measurable.of_eval fun z => measurable_pi_apply _
  have a3 : ∀ᵐ x ∂D.V.law, IsNetworkField D.F.U c C.κ₁ (C.field (C.restrict x))
      (C.weights (C.restrict x)) := ae_of_ae_map hres.aemeasurable hcut.networkField
  obtain ⟨κ, a5⟩ := hpair n S D hD
  filter_upwards [a1, a3, a5] with x x1 x3 x5 b z h hz
  rw [hw] at x1
  have hzz := Interp.self_mem_latticeBox 2 z
  have hh : 1 ≤ h := (x1.one_le_H z).trans (hz z hzz)
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  set O := latticeNbhd k' (D.gaps C.lam C.r₀) with hO
  set A' := C.field (C.restrict x) with hA'
  by_cases hzO : z ∈ latticeNbhd 1 O
  swap
  · -- the transfer is the identity on the faces of the cell
    have h0 : ∑ i : FacePlace 4 n, contactArea 4 n * |transfer O b (z, i) - b (z, i)| = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [Transfer.transfer_apply_of_eq_zero
          (Interp.cellCutoff_eq_zero (Transfer.face_point z i) hzO) b, sub_self, abs_zero,
          mul_zero]
    rw [h0]
    positivity
  have hwt : WeightBound (C.weights (C.restrict x)) 2 z h := fun z' hz' => by
    by_cases hg : z' ∈ D.gaps C.lam C.r₀
    · rw [ThinCut.weights, dite_eq_left hg]
      exact hh
    · rw [ThinCut.weights, dite_eq_right hg]
      exact hz z' hz'
  have hx5 : ∀ z, IsLevelOnePair D.F.U c₀ (D.V.weight (x z)) κ (D.env.map (x z))
      (D.companion (x z)) := fun z =>
    (x5 z).mono (x1.regular z).isNetwork (x1.one_le_H z) h3
  have fT : IsNetworkField 1 c₀ (max 1 κ) (oneField C x) (C.weights (C.restrict x)) :=
    isNetworkField_oneField C x hU1 ((hflat n 1 le_rfl).mono_const zero_le_one le_rfl h4) hx5 x3
  set E := ∑ z' ∈ latticeBox 2 z, cellE A' z' b with hEdef
  have eT : ∑ z' ∈ latticeBox 2 z, cellE (oneField C x) z' b = √D.F.U * E := by
    rw [hEdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' hz' => ?_
    rw [cellE, cellE, oneField_eq C x (ExtF.nbhd_mono (by omega) subset_rfl
      (ExtF.nbhd_box (ExtF.nbhd_nbhd _ _ _ hzO) hz')), energy_smul]
  obtain ⟨i1, i2⟩ := hI n 1 (max 1 κ) (oneField C x) _ fT b z h hwt
  rw [eT, one_mul, Real.sqrt_mul (Real.sqrt_nonneg _), sqrt_sqrt_eq hU0] at i1 i2
  have k1 := Change.sum_face_sub_interp_le (by norm_num) b z (fun y hy => (i1 y hy).1) i2
  have k2 : ∑ i : FacePlace 4 n, contactArea 4 n * |transfer O b (z, i) - b (z, i)| ≤
      ∑ i : FacePlace 4 n, contactArea 4 n *
        |b (z, i) - interp b (Contact.point (z, i))| := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (contactArea_pos 4 n).le
    have e1 : transfer O b (z, i) - b (z, i) =
        -(cellCutoff O (Contact.point ((z, i) : Contact 4 n)) *
          (b (z, i) - interp b (Contact.point (z, i)))) := by
      rw [transfer]; ring
    rw [e1, abs_neg, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Interp.abs_cellCutoff_le_one _ _)
  refine (k2.trans k1).trans ?_
  have h5 : h ^ cI ≤ h ^ (16 * cI) :=
    Real.rpow_le_rpow_of_exponent_le hh (by linarith only [hcI0])
  have h6 : 0 ≤ D.F.U ^ (1 / 4 : ℝ) * √E := by positivity
  calc 4 * ((4 : ℕ) : ℝ) * (cI * h ^ cI * (D.F.U ^ (1 / 4 : ℝ) * √E))
      = 16 * cI * h ^ cI * (D.F.U ^ (1 / 4 : ℝ) * √E) := by push_cast; ring
    _ ≤ 16 * cI * h ^ (16 * cI) * (D.F.U ^ (1 / 4 : ℝ) * √E) := by gcongr
    _ = 16 * cI * h ^ (16 * cI) * D.F.U ^ (1 / 4 : ℝ) * √E := by ring

end HDHC.ExtG
