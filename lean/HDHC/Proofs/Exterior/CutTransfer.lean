module

public import HDHC.Statements.Exterior.CutTransfer
import HDHC.Proofs.Exterior.CutExists.Flat
import HDHC.Proofs.Exterior.CutTransfer.Companion
import HDHC.Proofs.Exterior.CutTransfer.Field
import HDHC.Proofs.Exterior.CutTransfer.Mass
import HDHC.Proofs.Exterior.CutTransfer.OneField
import HDHC.Proofs.Three.LongRecord.Inputs
import HDHC.Proofs.Walk.ConstantMono
import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# `CutTransfer`: the transfer of functions across the gaps

Target `HDHC.CutTransfer.Stmt`.

The set `O` contains the gaps, and the collars contain all cells near `O`, `R₁ = k' + 3`. So on the
cells that the interpolation reads, `𝖠'` is `D_C` or the flat map, and `√U 𝖠'` agrees there with a
network field at level one. The estimate on the cells is `ExtG.exists_cut_bounds`; for the second
orientation it is used for the transposed fields. The estimate for the masses is that of (6.9).
-/

public section

open Matrix MeasureTheory

namespace HDHC.ExtG

variable {d n : ℕ}

private theorem cellE_transpose (A : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ)
    (v : Contact d n → ℝ) : cellE (fun i => (A i)ᵀ) z v = cellE A z v :=
  energy_transpose _ _

end HDHC.ExtG

namespace HDHC

open ExtG in
theorem CutTransfer.proof : CutTransfer.Stmt := by
  intro q hq c k' hc
  obtain ⟨cp, hcp, hpair⟩ := exists_levelOnePair q hq
  obtain ⟨cf, hcf, hflat⟩ := exists_flat_regular 4 (by norm_num)
  set c₀ : ℝ := max (max c q.s.c) (max cp cf) with hc₀
  have h1 : c ≤ c₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : q.s.c ≤ c₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : cp ≤ c₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : cf ≤ c₀ := (le_max_right _ _).trans (le_max_right _ _)
  have h1₀ : 1 ≤ c₀ := hc.trans h1
  have h0₀ : 0 ≤ c₀ := zero_le_one.trans h1₀
  obtain ⟨B₁, hB₁, hbd⟩ := exists_cut_bounds 4 (by norm_num) c₀ h1₀
  have hB₁0 : 0 ≤ B₁ := zero_le_one.trans hB₁
  set B : ℝ := B₁ + 4 * c₀ with hB
  have hB1 : B₁ ≤ B := by linarith only [hB, h0₀]
  have hB4 : 4 * c₀ ≤ B := by linarith only [hB, hB₁0]
  have hB0 : 0 ≤ B := hB₁0.trans hB1
  refine ⟨k' + 3, k' + q.s.k + 2, B, hB₁.trans hB1, ?_⟩
  intro n S _ _ D hD C _ hR hcut
  set ρ : ℕ := k' + q.s.k + 2 with hρ
  have hU1 : 1 ≤ D.F.U := hD.level.massLevel.level.one_le
  have hU0 : 0 ≤ D.F.U := zero_le_one.trans hU1
  have hE : D.env.IsEnvironment q.s D.K D.F.U :=
    LongRecord.isEnvironment_sideEnv hD.level.massLevel.environment D.side
  have hlaw : D.env.law = D.V.law := by
    rw [ThinData.env]; cases D.side <;> rfl
  have hw : ∀ x : Sample 4 S, D.env.weights x = fun z => D.V.weight (x z) := fun x => by
    rw [ThinData.env]; cases D.side <;> rfl
  have hmass : D.env.mass = D.m := by
    rw [ThinData.env]; cases D.side <;> rfl
  have a1 := hE.isNetworkField
  have a2 := hE.isSpeedMass
  rw [hlaw] at a1 a2
  have hres : Measurable C.restrict := Measurable.of_eval fun z => measurable_pi_apply _
  have a3 : ∀ᵐ x ∂D.V.law, IsNetworkField D.F.U c C.κ₁ (C.field (C.restrict x))
      (C.weights (C.restrict x)) := ae_of_ae_map hres.aemeasurable hcut.networkField
  have a4 : ∀ᵐ x ∂D.V.law, IsSpeedMass c k' (C.field (C.restrict x)) (C.weights (C.restrict x))
      (C.mass (C.restrict x)) := ae_of_ae_map hres.aemeasurable hcut.isSpeedMass
  obtain ⟨κ, a5⟩ := hpair n S D hD
  filter_upwards [a1, a2, a3, a4, a5, hcut.mass_eq] with x x1 x2 x3 x4 x5 x6 y a z h hz
  intro O A A' m' E E' N
  rw [hw] at x1 x2
  rw [hmass] at x2
  have hzz := Interp.self_mem_latticeBox ρ z
  have hh : 1 ≤ h := (x1.one_le_H z).trans (hz z hzz)
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  -- the weights
  have hwt : ∀ k ≤ ρ, WeightBound (fun z => D.V.weight (x z)) k z h := fun k hk z' hz' =>
    hz z' (Interp.latticeBox_mono hk z hz')
  have hwt' : ∀ k ≤ ρ, WeightBound (C.weights (C.restrict x)) k z h := fun k hk z' hz' => by
    by_cases hg : z' ∈ D.gaps C.lam C.r₀
    · rw [ThinCut.weights, dite_eq_left hg]
      exact hh
    · rw [ThinCut.weights, dite_eq_right hg]
      exact hwt k hk z' hz'
  have hρ2 : 2 ≤ ρ := by omega
  -- the cells near `O` are in the collars or in the gaps
  have hnear : z ∈ latticeNbhd 1 O → ∀ z' ∈ latticeBox 2 z,
      z' ∈ latticeNbhd C.r₁ (D.gaps C.lam C.r₀) := fun h1 z' h2 =>
    ExtF.nbhd_mono (by omega) subset_rfl (ExtF.nbhd_box (ExtF.nbhd_nbhd _ _ _ h1) h2)
  have hfar : z ∉ latticeNbhd C.r₁ (D.gaps C.lam C.r₀) → z ∉ latticeNbhd 1 O := fun h1 h2 =>
    h1 (hnear h2 z (Interp.self_mem_latticeBox 2 z))
  have hcases : z ∈ O ∨ (z ∉ D.gaps C.lam C.r₀ ∧ A' z = D.companion (x z)) ∨
      (z ∉ latticeNbhd 1 O ∧ A' z = A z) := by
    by_cases hzO : z ∈ O
    · exact Or.inl hzO
    have hg : z ∉ D.gaps C.lam C.r₀ := fun h => hzO (ExtF.subset_nbhd _ _ h)
    by_cases hr : z ∈ latticeNbhd C.r₁ (D.gaps C.lam C.r₀)
    · exact Or.inr (Or.inl ⟨hg, field_companion C x hg hr⟩)
    · exact Or.inr (Or.inr ⟨hfar hr, field_far C x hr⟩)
  -- the three fields
  have fA : IsNetworkField D.F.U c₀ D.env.rateBound A (fun z => D.V.weight (x z)) :=
    x1.mono_const h2
  have fD : IsNetworkField D.F.U c₀ C.κ₁ A' (C.weights (C.restrict x)) := x3.mono_const h1
  have hx5 : ∀ z, IsLevelOnePair D.F.U c₀ (D.V.weight (x z)) κ (D.env.map (x z))
      (D.companion (x z)) := fun z =>
    (x5 z).mono (x1.regular z).isNetwork (x1.one_le_H z) h3
  have fT : IsNetworkField 1 c₀ (max 1 κ) (oneField C x) (C.weights (C.restrict x)) :=
    isNetworkField_oneField C x hU1 ((hflat n 1 le_rfl).mono_const zero_le_one le_rfl h4) hx5 x3
  have hTeq : z ∈ latticeNbhd 1 O → ∀ z' ∈ latticeBox 2 z, oneField C x z' = √D.F.U • A' z' :=
    fun h1 z' h2 => oneField_eq C x (hnear h1 z' h2)
  have cell : IsCutCell D.F.U c₀ D.env.rateBound C.κ₁ (max 1 κ) h A A' (oneField C x)
      (fun z => D.V.weight (x z)) (C.weights (C.restrict x)) O z :=
    ⟨fA, fD, fT, hwt 2 hρ2, hwt' 2 hρ2, hTeq, hcases.imp id fun h1 =>
      h1.imp (fun h2 => by rw [h2.2]; exact (hx5 z).close) id⟩
  have cellT : IsCutCell D.F.U c₀ D.env.rateBound C.κ₁ (max 1 κ) h (fun i => (A i)ᵀ)
      (fun i => (A' i)ᵀ) (fun i => (oneField C x i)ᵀ)
      (fun z => D.V.weight (x z)) (C.weights (C.restrict x)) O z :=
    ⟨fA.transpose, fD.transpose, fT.transpose, hwt 2 hρ2, hwt' 2 hρ2,
      fun h1 z' h2 => by rw [hTeq h1 z' h2, transpose_smul],
      hcases.imp id fun h1 => h1.imp
        (fun h2 => by rw [h2.2]; exact (hx5 z).close_transpose)
        fun h2 => ⟨h2.1, by rw [h2.2]⟩⟩
  -- from the cells at distance two to those at distance `ρ`
  have hsub := Interp.latticeBox_mono hρ2 z
  have hEA : ∀ v, ∑ z' ∈ latticeBox 2 z, cellE A z' v ≤ E v := fun v =>
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z' _ _ =>
      (fA.regular z').isNetwork.energy_nonneg _
  have hEA' : ∀ v, ∑ z' ∈ latticeBox 2 z, cellE A' z' v ≤ E' v := fun v =>
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z' _ _ =>
      (fD.regular z').isNetwork.energy_nonneg _
  have hE0 : ∀ v, 0 ≤ ∑ z' ∈ latticeBox 2 z, cellE A z' v :=
    sum_cellE_nonneg (fun z => (fA.regular z).isNetwork) _
  have hE0' : ∀ v, 0 ≤ ∑ z' ∈ latticeBox 2 z, cellE A' z' v :=
    sum_cellE_nonneg (fun z => (fD.regular z).isNetwork) _
  have hBh : B₁ * h ^ B₁ ≤ B * h ^ B := mul_rpow_self_mono hB₁0 hB1 hh
  have hBh0 : 0 ≤ B * h ^ B := mul_nonneg hB0 (Real.rpow_nonneg hh0 _)
  have hroot : √((∑ z' ∈ latticeBox 2 z, cellE A z' y) * ∑ z' ∈ latticeBox 2 z, cellE A' z' a) ≤
      √(E y * E' a) :=
    Real.sqrt_le_sqrt (mul_le_mul (hEA y) (hEA' a) (hE0' a) ((hE0 y).trans (hEA y)))
  have hU4 : 0 ≤ D.F.U ^ (1 / 4 : ℝ) := Real.rpow_nonneg hU0 _
  have hfin : B₁ * h ^ B₁ * D.F.U ^ (1 / 4 : ℝ) *
      √((∑ z' ∈ latticeBox 2 z, cellE A z' y) * ∑ z' ∈ latticeBox 2 z, cellE A' z' a) ≤
        B * h ^ B * D.F.U ^ (1 / 4 : ℝ) * √(E y * E' a) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hBh hU4) hroot (Real.sqrt_nonneg _)
      (mul_nonneg hBh0 hU4)
  -- the masses
  have hmO : z ∉ O → ∀ s, m' (z, s) = D.m x (z, s) := fun hzO => x6 z fun z' h1 h2 =>
    hzO ⟨z', h2, fun i => by
      have h3 := Interp.mem_latticeBox.1 h1 i
      rw [abs_le]
      constructor <;> omega⟩
  set M : ℝ := c₀ * h ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le h1₀ (Real.one_le_rpow hh h0₀)
  have n1 : faceSum z m' ≤ M := (x4.mass_le z h (hwt' k' (by omega))).trans
    (mul_rpow_self_mono (zero_le_one.trans hc) h1 hh)
  have hsc : 0 ≤ q.s.c := (x1.regular z).const_nonneg (x1.one_le_H z)
  have n2 : faceSum z (D.m x) ≤ M := (x2.mass_le z h (hwt q.s.k (by omega))).trans
    (mul_rpow_self_mono hsc h2 hh)
  have hMB : 4 * M ≤ B * h ^ B := by
    have h5 : h ^ c₀ ≤ h ^ B :=
      Real.rpow_le_rpow_of_exponent_le hh (by linarith only [hB4, h0₀])
    calc 4 * M = 4 * c₀ * h ^ c₀ := by rw [hM]; ring
      _ ≤ B * h ^ B := mul_le_mul hB4 h5 (Real.rpow_nonneg hh0 _) hB0
  have hN0 : ∀ m : Contact 4 n → ℝ, (∀ i, contactArea 4 n ≤ m i) → ∀ v,
      0 ≤ ∑ z' ∈ latticeBox 2 z, faceSum z' (fun i => m i * v i ^ 2) ∧
        ∑ z' ∈ latticeBox 2 z, faceSum z' (fun i => m i * v i ^ 2) ≤ N m v := fun m hm v => by
    have h5 : ∀ z', 0 ≤ faceSum z' fun i => m i * v i ^ 2 := fun z' =>
      Finset.sum_nonneg fun s _ =>
        mul_nonneg ((contactArea_pos 4 n).le.trans (hm _)) (sq_nonneg _)
    exact ⟨Finset.sum_nonneg fun z' _ => h5 z',
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z' _ _ => h5 z'⟩
  obtain ⟨b1, b2⟩ := hbd n _ _ _ _ _ _ _ _ _ _ _ _ cell y a
  obtain ⟨b3, -⟩ := hbd n _ _ _ _ _ _ _ _ _ _ _ _ cellT y a
  simp only [cellE_transpose] at b3
  refine ⟨b1.trans hfin, b3.trans hfin, b2.trans ?_, ?_, ?_, fun hzr => ?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hBh (Real.sqrt_nonneg _)) (hEA y) (hE0 y)
      (mul_nonneg hBh0 (Real.sqrt_nonneg _))
  · have k1 := Transfer.abs_transferMass_le (by norm_num) x4.area_le x2.area_le hmO hM1 n1 n2 y a
    obtain ⟨l1, l2⟩ := hN0 _ x2.area_le y
    obtain ⟨l3, l4⟩ := hN0 _ x4.area_le a
    rw [mul_assoc, ← Real.sqrt_mul l1] at k1
    refine k1.trans (mul_le_mul (le_trans (by linarith only [hM1]) hMB)
      (Real.sqrt_le_sqrt (mul_le_mul l2 l4 l3 (l1.trans l2))) (Real.sqrt_nonneg _) hBh0)
  · obtain ⟨l1, l2⟩ := hN0 _ x2.area_le y
    exact (faceSum_transfer_sq_le (by norm_num) x4.area_le x2.area_le hmO n1 y).trans
      (mul_le_mul (le_trans (by linarith only [hM1]) hMB) l2 l1 hBh0)
  · have hr : z ∉ latticeNbhd C.r₁ (D.gaps C.lam C.r₀) := fun h5 =>
      hzr (ExtF.nbhd_mono (Nat.le_add_right _ _) subset_rfl h5)
    have e : A' z = A z := field_far C x hr
    exact ⟨Transfer.transferCell_eq_zero (hfar hr) (fun _ => e) y a,
      Transfer.transferCell_eq_zero (hfar hr) (fun _ => congrArg transpose e) y a,
      Transfer.transferMass_eq_zero (hfar hr) hmO y a⟩

end HDHC
