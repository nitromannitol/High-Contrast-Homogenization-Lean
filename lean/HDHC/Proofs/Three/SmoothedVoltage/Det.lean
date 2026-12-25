module

public import HDHC.Proofs.Three.SmoothedVoltage.Sample
public import HDHC.Proofs.Three.SmoothedVoltage.Region
public import HDHC.Proofs.Three.SmoothedVoltage.Cutoff
public import HDHC.Proofs.Compact.StationaryOscillation.Sample

/-!
# The two estimates for one sample, on the cells near `D`

`SmoothedVoltage.Stmt` (node AC17; Theorem `th:ac17`, steps 2, 3, 5 and the mass of step 7),
deterministic part: the finite sets of cells near `D`, and the two bounds of `IsCutSmoothing` from
the conclusions of C14 and C15, the weights near `D` and the energies on the enlargement of `D`.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.H10

open CompactK2 CompactK10

variable {d n : ℕ} {χ₀ : Vec d → ℝ} {L : Mat d} {D : Set (Fin d → ℤ)}

/-- The cutoff does not vanish only near `D`. -/
theorem mem_of_cut_ne_zero (hχ : IsBump χ₀) (hL : L.PosDef) {w : Fin d → ℤ} {y : Vec d}
    (hy : y - intVec w ∈ closedCell d) (h : ellipsoidCut χ₀ L D y ≠ 0) :
    w ∈ enlargeCells ((3 : ℝ) • L) D := by
  obtain ⟨u, hu, hm⟩ := exists_of_ellipsoidCut_ne_zero hχ hL h
  refine EllChange.mem_enlargeCells.2 ⟨u, hu, y - intVec w, hy, ?_⟩
  rwa [add_sub_cancel]

/-- The cells of a box of radius `j` around a cell near `D` are near `D`. -/
theorem box_mem (hL : L.PosDef) (hr : HasRadiusGE L 1) {b : ℝ} (hb : 0 < b) {j : ℕ}
    {z w : Fin d → ℤ} (hz : z ∈ enlargeCells (b • L) D) (hw : w ∈ latticeBox j z) {b' : ℝ}
    (hb' : b + j * d = b') : w ∈ enlargeCells (b' • L) D :=
  hb' ▸ EllChange.latticeBox_enlargeCells hL hr D hb hz hw

/-- The cells near `D` lie in the box in which the weights are controlled. -/
theorem box_subset_region {z₀ z : Fin d → ℤ} {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (hbd : b ≤ 3 + d) (hD : D ⊆ latticeBall z₀ ρ) (hz : z ∈ enlargeCells (b • L) D) {k R j : ℕ}
    (hR : ρ + (3 + d) * opNorm L + k + 3 ≤ R) (hj : j ≤ k + 2) :
    latticeBox j z ⊆ latticeBox R z₀ := by
  intro w hw
  have h1 := abs_le_of_mem_enlargeCells hρ hb hD hz
  have hN : 0 ≤ opNorm L := norm_nonneg _
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hw ⊢
  have h2 : ∀ i, |w i - z₀ i| ≤ (R : ℤ) := by
    intro i
    have h3 := abs_le.1 (h1 i)
    have h4 : b * opNorm L ≤ (3 + d) * opNorm L := mul_le_mul_of_nonneg_right hbd hN
    have h5 : (j : ℝ) ≤ k + 2 := by exact_mod_cast hj
    have h6 : (z i : ℝ) - j ≤ w i := by exact_mod_cast hw.1 i
    have h7 : (w i : ℝ) ≤ z i + j := by exact_mod_cast hw.2 i
    have h8 : |(w i : ℝ) - z₀ i| ≤ (R : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [h3.1, h3.2]
    exact_mod_cast h8
  exact ⟨fun i => by have := abs_le.1 (h2 i); omega, fun i => by have := abs_le.1 (h2 i); omega⟩

/-- The sum of `cellDeriv` from the counting bound of C14 on a set that contains the cells. -/
theorem sum14 (N : Finset (Fin d → ℤ)) (L A : Mat d) {s : Vec d → ℝ} (hs : ContDiff ℝ ∞ s)
    (𝒰 : Set (Vec d)) (hsub : ∀ w ∈ N, ∀ y ∈ closedCell d, intVec w + y ∈ 𝒰) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ i ≤ d + 1, ∀ j : Fin i → Fin d, ∀ y₁ : Vec d,
      ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ 𝒰}, ENNReal.ofReal (vecNormSq (coordDeriv L j
        (fun y' => A *ᵥ vecGrad s y') (intVec z + y₁))) ≤ ENNReal.ofReal B) :
    ∑ w ∈ N, cellDeriv L (fun y => toEuc d (A *ᵥ vecGrad s y)) (intVec w) ≤
      (∑ m : Fin (d + 2), ∑ _I : Fin m → Fin d, (1 : ℝ)) * B := by
  have hg := CutGeom.contDiff_grad (A := A) hs
  have hf : ContDiff ℝ ∞ fun y => toEuc d (A *ᵥ vecGrad s y) := (toEuc d).contDiff.comp hg
  refine sum_cellDeriv_le N _ (fun q _ I => (contDiff_coordDeriv L I hf).continuous) hB
    fun q hq I y hy => ?_
  set g : (Fin d → ℤ) → ℝ≥0∞ := fun w => ENNReal.ofReal (vecNormSq (coordDeriv L I
    (fun y' => A *ᵥ vecGrad s y') (intVec w + y))) with hgdef
  have e : ∀ w : Fin d → ℤ, ENNReal.ofReal (‖coordDeriv L I
      (fun y => toEuc d (A *ᵥ vecGrad s y)) (intVec w + y)‖ ^ 2) = g w := by
    intro w
    have e : coordDeriv L I (fun y => toEuc d (A *ᵥ vecGrad s y)) (intVec w + y) =
        toEuc d (coordDeriv L I (fun y => A *ᵥ vecGrad s y) (intVec w + y)) :=
      coordDeriv_clm L I hg (toEuc d) _
    rw [e, norm_toEuc, ← vecNormSq_eq_eLen_sq]
  simp only [e]
  have h4 : ∑ w ∈ N, g w ≤ ∑' z : {z : Fin d → ℤ | intVec z + y ∈ 𝒰}, g z := by
    rw [← Finset.tsum_subtype' N g]
    exact ENNReal.tsum_mono_subtype g fun w hw => hsub w hw y hy
  exact h4.trans (h q hq I y)

/-- The oscillation at the centres from the counting bound of C15. -/
theorem sum15 (N : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) (s : Vec d → ℝ) (𝒰 : Set (Vec d))
    (hsub : ∀ w ∈ N, intVec w ∈ 𝒰) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
      ENNReal.ofReal ((cellStep v (intVec z) - s (intVec z)) ^ 2) ≤ ENNReal.ofReal B) :
    ∑ w ∈ N, (s (intVec w) - areaMean (cellVolt v w)) ^ 2 ≤ B := by
  set g : (Fin d → ℤ) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((cellStep v (intVec w) - s (intVec w)) ^ 2) with hg
  refine (ENNReal.ofReal_le_ofReal_iff hB).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have h2 : ∀ w, ENNReal.ofReal ((s (intVec w) - areaMean (cellVolt v w)) ^ 2) = g w := by
    intro w
    have e : cellStep v (intVec w) = areaMean (cellVolt v w) := by
      rw [cellStep, cellIndex_intVec]
    simp only [hg, e]
    rw [sub_sq_comm]
  simp only [h2]
  have h3 : ∑ w ∈ N, g w ≤ ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g z := by
    rw [← Finset.tsum_subtype' N g]
    exact ENNReal.tsum_mono_subtype g fun w hw => hsub w hw
  exact h3.trans h

/-- The bound `ρ` of the oscillation, on the cells near `D`. -/
theorem osc_det (hd : 1 ≤ d) (hχ : IsBump χ₀) (hL : L.PosDef) (hr : HasRadiusGE L 1)
    {A K : Mat d} {S κ C₁ C₂ U c₁ κ₀ cI cA h P B14 B15 : ℝ}
    (hg : CutGeom d A K L S κ C₁ C₂ (ellipsoidCut χ₀ L D)) {s : Vec d → ℝ}
    (hs : ContDiff ℝ ∞ s) (hU : 1 ≤ U) (hUS : U ≤ S ^ 2)
    {Af : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (hA : IsNetworkField U c₁ κ₀ Af H)
    (hcI : 0 ≤ cI) (hcA : 0 ≤ cA) (hh : 0 ≤ h)
    (hI : ∀ (v : Contact d n → ℝ) (z : Fin d → ℤ), (∀ w ∈ latticeBox 2 z, H w ≤ h) →
      ∀ y, y - intVec z ∈ closedCell d → |interp v y - boxMean (latticeBox 2 z) v| ≤
        cI * h ^ cI * √(U * ∑ w ∈ latticeBox 2 z, cellE Af w v))
    (hArea : ∀ (v : Contact d n → ℝ) (z : Fin d → ℤ), (∀ w ∈ latticeBox 2 z, H w ≤ h) →
      ∑ w ∈ latticeBox 2 z, areaNormSq (fun a => cellVolt v w a - boxMean (latticeBox 2 z) v) ≤
        cA * h ^ cA * U * ∑ w ∈ latticeBox 2 z, cellE Af w v)
    (v : Contact d n → ℝ) (z₀ : Fin d → ℤ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hD : D ⊆ latticeBall z₀ ρ₀)
    {k R : ℕ} (hR : ρ₀ + (3 + d) * opNorm L + k + 3 ≤ R) (hH : ∀ w ∈ latticeBox R z₀, H w ≤ h)
    (D' : Finset (Fin d → ℤ))
    (hD' : ∀ b : ℝ, 0 ≤ b → b ≤ 3 + 3 * d → ∀ z ∈ enlargeCells (b • L) D, z ∈ D')
    (hP : ∑ w ∈ D', cellE Af w v ≤ P)
    (h14 : ∀ i ≤ d + 1, ∀ j : Fin i → Fin d, ∀ y₁ : Vec d,
      ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ nbhd L D (4 + 3 * d)},
        ENNReal.ofReal (vecNormSq (coordDeriv L j (fun y' => A *ᵥ vecGrad s y') (intVec z + y₁))) ≤
        ENNReal.ofReal B14)
    (h15 : ∑' z : {z : Fin d → ℤ | intVec z ∈ nbhd L D (4 + 3 * d)},
      ENNReal.ofReal ((cellStep v (intVec z) - s (intVec z)) ^ 2) ≤ ENNReal.ofReal B15)
    (hB14 : 0 ≤ B14) (hB15 : 0 ≤ B15) :
    ∃ ρ : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ ρ z) ∧
      ∑' z, ENNReal.ofReal (ρ z ^ 2) ≤ ENNReal.ofReal
        (oscConst d κ C₁ C₂ (cI * h ^ cI) (√(cA * h ^ cA)) *
          ((∑ m : Fin (d + 2), ∑ _I : Fin m → Fin d, (1 : ℝ)) * B14 / S ^ 2 + P + B15 / S ^ 4)) ∧
      ∀ z, IsCellBound K (ellipsoidCut χ₀ L D) s v z (ρ z) := by
  have hfin : ∀ b : ℝ, (enlargeCells (b • L) D).Finite := fun b =>
    EllChange.finite_enlargeCells _ hρ₀ hD
  obtain ⟨N1, hN1⟩ : ∃ N : Finset (Fin d → ℤ), ∀ z, z ∈ N ↔ z ∈ enlargeCells ((3 + d : ℝ) • L) D :=
    ⟨(hfin _).toFinset, fun z => (hfin _).mem_toFinset⟩
  obtain ⟨N2, hN2⟩ : ∃ N : Finset (Fin d → ℤ),
      ∀ z, z ∈ N ↔ z ∈ enlargeCells ((3 + 2 * d : ℝ) • L) D :=
    ⟨(hfin _).toFinset, fun z => (hfin _).mem_toFinset⟩
  obtain ⟨N3, hN3⟩ : ∃ N : Finset (Fin d → ℤ),
      ∀ z, z ∈ N ↔ z ∈ enlargeCells ((3 + 3 * d : ℝ) • L) D :=
    ⟨(hfin _).toFinset, fun z => (hfin _).mem_toFinset⟩
  have h3d : (0 : ℝ) < 3 + d := by positivity
  have h32d : (0 : ℝ) < 3 + 2 * d := by positivity
  have h12 : ∀ z ∈ N1, latticeBox 1 z ⊆ N2 := fun z hz w hw =>
    (hN2 w).2 (box_mem hL hr h3d ((hN1 z).1 hz) hw (by push_cast; ring))
  have h13 : ∀ z ∈ N1, latticeBox 2 z ⊆ N3 := fun z hz w hw =>
    (hN3 w).2 (box_mem hL hr h3d ((hN1 z).1 hz) hw (by push_cast; ring))
  have hzero : ∀ z ∉ N1, ∀ w ∈ latticeBox 1 z, ∀ y, y - intVec w ∈ closedCell d →
      ellipsoidCut χ₀ L D y = 0 := by
    intro z hz w hw y hy
    by_contra hne
    exact hz ((hN1 z).2 (box_mem hL hr (by norm_num) (mem_of_cut_ne_zero hχ hL hy hne)
      (mem_box_comm hw) (by push_cast; ring)))
  have hN1box : ∀ z ∈ N1, latticeBox 2 z ⊆ latticeBox R z₀ := fun z hz =>
    box_subset_region hρ₀ h3d.le le_rfl hD ((hN1 z).1 hz) hR (by omega)
  have hcell : ∀ w ∈ N2, ∀ y, y - intVec w ∈ closedCell d → y ∈ nbhd L D (4 + 3 * d) := by
    intro w hw y hy
    obtain ⟨u, hu, hm⟩ := mem_iUnion₂.1 (cell_subset hL hr h32d ((hN2 w).1 hw) hy)
    exact mem_iUnion₂.2 ⟨u, hu, ellipsoid_smul_subset _ L (by positivity) (by linarith) hm⟩
  have h14s := sum14 N2 L A hs (nbhd L D (4 + 3 * d))
    (fun w hw y hy => hcell w hw _ (by rwa [add_sub_cancel_left])) hB14 h14
  have h15s := sum15 N2 v s (nbhd L D (4 + 3 * d))
    (fun w hw => hcell w hw _ (by
      rw [sub_self]
      intro i
      simp)) hB15 h15
  have hE0 : ∀ w, 0 ≤ cellE Af w v := fun w => (hA.regular w).isNetwork.energy_nonneg _
  have hint : ∀ z ∈ N1, ∀ y, y - intVec z ∈ closedCell d →
      |interp v y - boxMean (latticeBox 2 z) v| ≤
        cI * h ^ cI * √(U * ∑ w ∈ latticeBox 2 z, cellE Af w v) := fun z hz =>
    hI v z fun w hw => hH w (hN1box z hz hw)
  have harea : ∀ z ∈ N1, ∀ w ∈ latticeBox 2 z,
      |areaMean (cellVolt v w) - boxMean (latticeBox 2 z) v| ≤
        √(cA * h ^ cA) * √(U * ∑ w ∈ latticeBox 2 z, cellE Af w v) := by
    intro z hz w hw
    have h1 := hArea v z fun w hw => hH w (hN1box z hz hw)
    obtain ⟨b, hb⟩ : ∃ b, b = boxMean (latticeBox 2 z) v := ⟨_, rfl⟩
    rw [← hb] at h1 ⊢
    have h2 : areaNormSq (fun a => cellVolt v w a - b) ≤
        cA * h ^ cA * U * ∑ w ∈ latticeBox 2 z, cellE Af w v :=
      (Finset.single_le_sum (f := fun w => areaNormSq (fun a => cellVolt v w a - b))
        (fun _ _ => areaNormSq_nonneg _) hw).trans h1
    have h3 : areaMean (fun a => cellVolt v w a - b) = areaMean (cellVolt v w) - b := by
      rw [areaMean_sub]
      have h4 := Interp.areaMean_affine (n := n) hd (0 : Vec d) b w
      have e : (cellVolt (fun x : Contact d n => vecDot (0 : Vec d) x.point + b) w) =
          fun _ => b := by
        funext a
        simp [cellVolt, vecDot]
      rw [e] at h4
      have e' : vecDot (0 : Vec d) (intVec w) + b = b := by simp [vecDot]
      rw [h4, e']
    have h5 := norm_areaMean_sq_le hd (fun a => cellVolt v w a - b)
    rw [h3, Real.norm_eq_abs] at h5
    have h6 : 0 ≤ cA * h ^ cA := mul_nonneg hcA (Real.rpow_nonneg hh _)
    rw [← Real.sqrt_mul h6]
    refine Real.le_sqrt_of_sq_le (h5.trans (h2.trans_eq ?_))
    ring
  have hPE : ∑ w ∈ N3, cellE Af w v ≤ P := by
    have hsub : N3 ⊆ D' := fun w hw => hD' _ (by positivity) le_rfl w ((hN3 w).1 hw)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hE0 z).trans hP
  obtain ⟨ρ, hρ0, hρz, hρs, hρc⟩ := exists_osc hg hr hs hU hUS
    (mul_nonneg hcI (Real.rpow_nonneg hh _)) (Real.sqrt_nonneg (cA * h ^ cA)) v
    (fun w => cellE Af w v) hE0 N1 N2 N3 h12 h13 hzero hint harea h14s h15s hPE
  refine ⟨ρ, hρ0, ?_, hρc⟩
  rw [tsum_eq_sum (s := N1) fun z hz => by rw [hρz z hz, sq, mul_zero, ENNReal.ofReal_zero],
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal hρs

/-- The mass of the cut smoothing against the mass of a second sample. -/
theorem mass_det (hd : 1 ≤ d) (hχ : IsBump χ₀) (hL : L.PosDef) (hr : HasRadiusGE L 1)
    {Cms : ℝ} (hCms : 0 ≤ Cms)
    (hsup : ∀ (φ : Contact d n → ℝ) (N N' : Finset (Fin d → ℤ)),
      (∀ z ∈ N, ∀ q ∈ twoBall d, cellIndex (intVec z - L *ᵥ q) ∈ N') →
      ∃ Φ : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ Φ z) ∧
        (∀ z ∈ N, ∀ ξ ∈ closedCell d,
          |kernelMean χ₀ L (cellStep φ) (intVec z + ξ)| ≤ Φ z) ∧
        ∑ z ∈ N, Φ z ^ 2 ≤ Cms * ∑ w ∈ N', areaMean (cellVolt φ w) ^ 2)
    {t U c₁ κ₀ : ℝ} (ht : 0 < t) {Af : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : IsNetworkField U c₁ κ₀ Af H) {m m' v f : Contact d n → ℝ}
    {l k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : ∀ z, IsZeroTotal (k z)) {p : Vec d}
    (hm : ∀ x, contactArea d n ≤ m x) (hm' : ∀ x, 0 ≤ m' x) (z₀ : Fin d → ℤ) {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hD : D ⊆ latticeBall z₀ ρ₀) {j R : ℕ}
    (hR : ρ₀ + (3 + d) * opNorm L + j + 3 ≤ R) (D' : Finset (Fin d → ℤ))
    (hD' : ∀ b : ℝ, 0 ≤ b → b ≤ 5 + 2 * d → ∀ z ∈ enlargeCells (b • L) D, z ∈ D')
    {P : ℝ} (hP : ∑ z ∈ D', sourceEnergy U t Af m v f l k p z ≤ P) {mb : ℝ} (hmb0 : 0 ≤ mb)
    (hmb : ∀ z, latticeBox j z ⊆ latticeBox R z₀ → faceSum z m' ≤ mb) :
    ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun y =>
        m' y * (ellipsoidCut χ₀ L D y.point *
          (kernelMean χ₀ L (cellStep v) y.point - vecDot p y.point)) ^ 2) ≤
      ENNReal.ofReal (mb * massConst d Cms * P) := by
  have hdet : L.det ≠ 0 := hL.det_pos.ne'
  have hfin : ∀ b : ℝ, (enlargeCells (b • L) D).Finite := fun b =>
    EllChange.finite_enlargeCells _ hρ₀ hD
  obtain ⟨N0, hN0⟩ : ∃ N : Finset (Fin d → ℤ), ∀ z, z ∈ N ↔ z ∈ enlargeCells ((3 : ℝ) • L) D :=
    ⟨(hfin _).toFinset, fun z => (hfin _).mem_toFinset⟩
  obtain ⟨Nm, hNm⟩ : ∃ N : Finset (Fin d → ℤ),
      ∀ z, z ∈ N ↔ z ∈ enlargeCells ((5 + d : ℝ) • L) D :=
    ⟨(hfin _).toFinset, fun z => (hfin _).mem_toFinset⟩
  have h5d : (0 : ℝ) < 5 + d := by positivity
  have hda : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN0N : ∀ z ∈ N0, ∀ q ∈ twoBall d, cellIndex (intVec z - L *ᵥ q) ∈ Nm := by
    intro z hz q hq
    obtain ⟨u, hu, y, hy, hm⟩ := EllChange.mem_enlargeCells.1 ((hN0 z).1 hz)
    refine (hNm _).2 (EllChange.mem_enlargeCells.2 ⟨u, hu,
      intVec z - L *ᵥ q - intVec (cellIndex (intVec z - L *ᵥ q)), sub_cellIndex_mem _, ?_⟩)
    rw [add_sub_cancel]
    rw [mem_ellipsoid_smul_iff hdet (by norm_num : (0 : ℝ) < 3)] at hm
    rw [mem_ellipsoid_smul_iff hdet h5d]
    have h1 : eLen (L⁻¹ *ᵥ y) ≤ d := by
      have h2 := eLen_inv_le_of_radius (isUnit_iff_ne_zero.2 hdet) hr y
      refine h2.trans ((eLen_le_of_mem_closedCell hy).trans ?_)
      have h3 : √(d : ℝ) ≤ d := by
        refine Real.sqrt_le_iff.2 ⟨hda, ?_⟩
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have := Real.sqrt_nonneg (d : ℝ)
      linarith
    have e : L⁻¹ *ᵥ (intVec z - L *ᵥ q - intVec u) =
        L⁻¹ *ᵥ (intVec z + y - intVec u) + (-q) + -(L⁻¹ *ᵥ y) := by
      have e1 : intVec z - L *ᵥ q - intVec u =
          (intVec z + y - intVec u) - L *ᵥ q - y := by abel
      have e2 : L⁻¹ *ᵥ (L *ᵥ q) = q := by
        rw [mulVec_mulVec, nonsing_inv_mul L (isUnit_iff_ne_zero.2 hdet), one_mulVec]
      rw [e1, mulVec_sub, mulVec_sub, e2]
      abel
    rw [e]
    have h4 := eLen_add_le (L⁻¹ *ᵥ (intVec z + y - intVec u) + -q) (-(L⁻¹ *ᵥ y))
    have h5 := eLen_add_le (L⁻¹ *ᵥ (intVec z + y - intVec u)) (-q)
    rw [CompactK10.eLen_neg] at h4 h5
    change eLen q < 2 at hq
    linarith
  obtain ⟨Φ, -, hΦ, hΦs⟩ := hsup (fun y => v y - vecDot p y.point) N0 Nm hN0N
  have hN0D : N0 ⊆ D' := fun w hw => hD' 3 (by norm_num) (by linarith) w ((hN0 w).1 hw)
  have hNmD : ∀ w ∈ Nm, latticeBox 1 w ⊆ D' := fun w hw u hu =>
    hD' _ (by positivity) le_rfl u
      (box_mem hL hr h5d ((hNm w).1 hw) hu (by push_cast; ring))
  have hχout : ∀ z ∉ N0, ∀ y, y - intVec z ∈ closedCell d → ellipsoidCut χ₀ L D y = 0 := by
    intro z hz y hy
    by_contra hne
    exact hz ((hN0 z).2 (mem_of_cut_ne_zero hχ hL hy hne))
  have hχabs : ∀ y, |ellipsoidCut χ₀ L D y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (ellipsoidCut_nonneg hχ hL y)]
    exact ellipsoidCut_le_one hχ hL y
  have hmbN : ∀ z ∈ N0, faceSum z m' ≤ mb := fun z hz =>
    hmb z (box_subset_region hρ₀ (by norm_num) (by linarith) hD ((hN0 z).1 hz) hR (by omega))
  exact mass_bound hd hχ hL ht hA hk hm hm' N0 Nm D' hχout hχabs hN0D hNmD hmb0 hmbN hCms hΦ
    hΦs hP

end HDHC.H10
