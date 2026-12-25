module

public import HDHC.Proofs.Exterior.OneLevelCube.Trial
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Compact.LocalMeasurement.Cells

/-!
# Where the pieces of the trial vanish, and costs cell by cell

The two parts of the first cut and every returned band vanish away from the boundary of the cube,
and a cost is obtained from majorants on the cells where the piece does not vanish.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open MeanPotential CutCorrection

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-! ## The cells near the boundary -/

/-- The cells of the cube at distance less than `R` from its boundary. -/
@[expose] noncomputable def boundaryCells (z₀ : Fin d → ℤ) (L R : ℕ) : Finset (Fin d → ℤ) :=
  open Classical in
  (cubeCells z₀ L).filter fun z => ∃ i, z i - z₀ i < R ∨ z₀ i + L - 1 - z i < R

theorem card_slab_cells (z₀ : Fin d → ℤ) (L m : ℕ) (i : Fin d) (a : ℤ) :
    (Fintype.piFinset (Function.update (fun j => Finset.Ico (z₀ j) (z₀ j + L)) i
      (Finset.Ico a (a + m)))).card = m * L ^ (d - 1) := by
  classical
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  · simp
  · rw [Finset.prod_congr rfl (g := fun _ => L), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp

theorem card_boundaryCells_le (z₀ : Fin d → ℤ) (L R : ℕ) :
    (boundaryCells z₀ L R).card ≤ 2 * d * R * L ^ (d - 1) := by
  classical
  set T : Fin d → ℤ → Finset (Fin d → ℤ) := fun i a => Fintype.piFinset
    (Function.update (fun j => Finset.Ico (z₀ j) (z₀ j + L)) i (Finset.Ico a (a + R))) with hT
  have hsub : boundaryCells z₀ L R ⊆
      Finset.univ.biUnion fun i => T i (z₀ i) ∪ T i (z₀ i + L - R) := by
    intro z hz
    rw [boundaryCells, Finset.mem_filter] at hz
    obtain ⟨hzc, i, hi⟩ := hz
    have hzc' : ∀ j, z₀ j ≤ z j ∧ z j < z₀ j + L := fun j =>
      Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hzc j)
    have key : ∀ a : ℤ, a ≤ z i → z i < a + R → z ∈ T i a := by
      intro a h1 h2
      refine Fintype.mem_piFinset.2 fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact Finset.mem_Ico.2 ⟨h1, h2⟩
      · rw [Function.update_of_ne hj]
        exact Finset.mem_Ico.2 (hzc' j)
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union.2 ?_⟩
    have := hzc' i
    rcases hi with hi | hi
    · exact Or.inl (key _ (by omega) (by omega))
    · exact Or.inr (key _ (by omega) (by omega))
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => 2 * (R * L ^ (d - 1))) fun i _ => ?_).trans
    (le_of_eq ?_)
  · refine (Finset.card_union_le _ _).trans (le_of_eq ?_)
    simp only [hT, card_slab_cells, two_mul]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- The bounds of a deep cell of the cube. -/
theorem deep_of_notMem {z₀ z : Fin d → ℤ} {L R : ℕ} (hz : z ∈ cubeCells z₀ L)
    (h : z ∉ boundaryCells z₀ L R) (i : Fin d) :
    (R : ℤ) ≤ z i - z₀ i ∧ (R : ℤ) ≤ z₀ i + L - 1 - z i := by
  classical
  rw [boundaryCells, Finset.mem_filter] at h
  push Not at h
  exact h hz i

theorem mem_innerBox_of_deep {z₀ z : Fin d → ℤ} {L R : ℕ} (hz : z ∈ cubeCells z₀ L)
    (h : z ∉ boundaryCells z₀ L R) {y : Vec d} {t a : ℝ} (hy : ∀ i, |y i - z i| ≤ t)
    (ha : a + t ≤ R + 1 / 2) : y ∈ innerBox z₀ L a := by
  intro i
  obtain ⟨h1, h2⟩ := deep_of_notMem hz h i
  have h3 : (R : ℝ) ≤ z i - z₀ i := by exact_mod_cast h1
  have h4 : (R : ℝ) ≤ z₀ i + L - 1 - z i := by exact_mod_cast h2
  have h5 := abs_le.1 (hy i)
  constructor <;> linarith [h5.1, h5.2]

/-! ## Vanishing on deep cells -/

theorem centeredPrice_zero {A : CellMap d n} (hA : IsNetwork A) (U : ℝ) :
    centeredPrice U A 0 0 = 0 := by
  have e : centerCurrent (0 : Terminal d n → ℝ) = 0 := by
    funext a
    simp [centerCurrent]
  rw [centeredPrice, unitPrice, e, smul_zero, K11.price_zero_zero hA]

theorem faceFlux_eq_zero {V : Vec d → Vec d} {w : Fin d → ℤ} (a : Terminal d n)
    (h : ∀ y, y - intVec w ∈ closedCell d → V y = 0) : faceFlux V w a = 0 := by
  have h1 := abs_faceFlux_le (n := n) (V := V) w a (B := 0) fun y hy => by rw [h y hy, norm_zero]
  rw [mul_zero] at h1
  exact abs_nonpos_iff.1 h1

section Deep

variable {ρ θ : Vec d → ℝ} {M₁ : ℝ} {z : Fin d → ℤ}

theorem vecGrad_eq_zero_of_eq_one {r : Vec d → ℝ} (h1 : ∀ y, r y ≤ 1) {y : Vec d}
    (hy : r y = 1) (i : Fin d) : vecGrad r y i = 0 := by
  have h : IsLocalMax r y := Filter.Eventually.of_forall fun x => by
    rw [hy]
    exact h1 x
  rw [vecGrad, h.fderiv_eq_zero]
  rfl

theorem cutXi_eq_zero (hρ : IsBump ρ) (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1)
    {y : Vec d} (hy : ∀ i, |y i - z i| ≤ 5) : cutXi ρ θ y = 0 := by
  have hκ : Integrable (meanKernel ρ (1 : Mat d)) :=
    (contDiff_meanKernel hρ.contDiff _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_meanKernel (hasCompactSupport_bump hρ) posDef_one')
  have e : kernelMean ρ 1 θ y = 1 := by
    rw [kernelMean_eq_integral]
    have e1 : (fun t => meanKernel ρ (1 : Mat d) t • θ (y - t)) = meanKernel ρ (1 : Mat d) := by
      funext t
      by_cases h0 : meanKernel ρ (1 : Mat d) t = 0
      · simp [h0]
      have ht : ‖t‖ ≤ 1 := by
        rw [one_eq_length d] at h0
        exact norm_le_of_meanKernel_ne_zero hρ one_pos h0
      rw [h, smul_eq_mul, mul_one]
      intro i
      have h1 := (norm_le_pi_norm t i).trans ht
      rw [Real.norm_eq_abs] at h1
      have h2 := abs_sub (y i - z i) (t i)
      rw [sub_right_comm] at h2
      simp only [Pi.sub_apply]
      linarith [hy i]
    rw [e1, integral_meanKernel hρ posDef_one']
  rw [cutXi, e, sub_self]

theorem partA_eq_zero (hρ : IsBump ρ) (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1)
    (p : Vec d) (v : Contact d n → ℝ) (H : (Fin d → ℤ) → Terminal d n → ℝ) :
    partAVolt ρ θ p v z = 0 ∧ partACurrent ρ θ H z = 0 := by
  have h0 : ∀ a : Terminal d n, cutXi ρ θ (intVec z + a.point) = 0 := by
    intro a
    refine cutXi_eq_zero hρ h fun i => ?_
    have h1 := Terminal.point_mem a i
    simp only [Pi.add_apply, intVec, add_sub_cancel_left]
    linarith
  constructor <;> funext a
  · simp only [partAVolt, h0, zero_mul, Pi.zero_apply]
  · simp only [partACurrent, h0, zero_mul, Pi.zero_apply]

theorem cutShift_eq_zero (hρ : IsBump ρ) (hθ1 : ∀ y, θ y ≤ 1)
    (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1) (q : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (a : Terminal d n) : cutShift ρ θ q H z a = 0 := by
  by_contra hne
  have h' : ∑' u, ∑' w, pathCrossing u w (glue z a).1 a.dir * (∫ y in closedCell d,
      vecDot (cellFlux ρ q (H u) u (intVec w + y)) (vecGrad θ (intVec w + y))) ≠ 0 := by
    intro h0
    refine hne ?_
    unfold cutShift transferCurrent
    rw [h0, mul_zero, neg_zero]
  have hg : ∀ i, |(glue z a).1 i - z i| ≤ 1 := by
    intro i
    simp only [glue]
    split_ifs with hpos
    · simp
    · rw [Pi.sub_apply, Pi.single_apply]
      split_ifs <;> simp
  obtain ⟨u, hu⟩ : ∃ u, ∑' w, pathCrossing u w (glue z a).1 a.dir * (∫ y in closedCell d,
      vecDot (cellFlux ρ q (H u) u (intVec w + y)) (vecGrad θ (intVec w + y))) ≠ 0 := by
    by_contra hc
    exact h' (by simp [not_exists_not.1 hc])
  obtain ⟨w, hw⟩ : ∃ w, pathCrossing u w (glue z a).1 a.dir * (∫ y in closedCell d,
      vecDot (cellFlux ρ q (H u) u (intVec w + y)) (vecGrad θ (intVec w + y))) ≠ 0 := by
    by_contra hc
    exact hu (by simp [not_exists_not.1 hc])
  have hc := left_ne_zero_of_mul hw
  have hτ := right_ne_zero_of_mul hw
  obtain ⟨y, hy, hne'⟩ : ∃ y ∈ closedCell d,
      vecDot (cellFlux ρ q (H u) u (intVec w + y)) (vecGrad θ (intVec w + y)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hτ (setIntegral_eq_zero_of_forall_eq_zero hcon)
  have hflux : cellFlux ρ q (H u) u (intVec w + y) ≠ 0 := by
    intro h0
    refine hne' ?_
    simp only [h0, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hwu : ∀ i, |w i - u i| ≤ 2 := by
    intro i
    have h1 := abs_sub_le_of_cellFlux_ne_zero hρ hflux i
    have h2 := hy i
    simp only [Pi.add_apply, intVec] at h1
    have h3 : |((w i : ℝ) - u i)| ≤ 2 := by
      have h4 := abs_sub ((w i : ℝ) + y i - u i) (y i)
      have e : (w i : ℝ) + y i - u i - y i = w i - u i := by ring
      rw [e] at h4
      linarith
    exact_mod_cast h3
  have hwz : ∀ i, |w i - z i| ≤ 5 := by
    intro i
    have h1 := abs_sub_le_of_crossing hc i
    have h2 := hwu i
    have h3 := hg i
    have h4 := abs_sub_le (w i) (u i) ((glue z a).1 i)
    have h5 := abs_sub_le (w i) ((glue z a).1 i) (z i)
    rw [abs_sub_comm (u i) ((glue z a).1 i)] at h4
    omega
  refine hne' ?_
  have h0 : ∀ i, vecGrad θ (intVec w + y) i = 0 := by
    intro i
    refine vecGrad_eq_zero_of_eq_one hθ1 (h _ fun j => ?_) i
    have h1 : |((w j : ℝ) - z j)| ≤ 5 := by exact_mod_cast hwz j
    have h2 := hy j
    have h3 := abs_add_le ((w j : ℝ) - z j) (y j)
    have e : (intVec w + y) j - z j = (w j : ℝ) - z j + y j := by
      simp only [Pi.add_apply, intVec]
      ring
    rw [e]
    linarith
  simp only [vecDot, h0, mul_zero, Finset.sum_const_zero]

theorem partB_eq_zero (hρ : IsBump ρ) (hθ1 : ∀ y, θ y ≤ 1)
    (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1) (p q : Vec d) (v : Contact d n → ℝ)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) :
    partBVolt ρ θ p v z = 0 ∧ partBCurrent ρ θ q H z = 0 := by
  have hcell : ∀ y : Vec d, y - intVec z ∈ closedCell d → ∀ i, |y i - z i| ≤ 5 := by
    intro y hy i
    exact (hy i).trans (by norm_num)
  have h0 : ∀ a : Terminal d n, cutXi ρ θ (intVec z + a.point) = 0 := fun a =>
    cutXi_eq_zero hρ h (hcell _ (point_sub_mem_cell z a))
  constructor <;> funext a
  · simp only [partBVolt, partBFun, h0, zero_mul, Pi.zero_apply]
  have e1 : faceFlux (cutB ρ θ (fluxField ρ q H)) z a = 0 := by
    refine faceFlux_eq_zero a fun y hy => ?_
    have h1 : vecGrad θ y = 0 := by
      funext i
      exact vecGrad_eq_zero_of_eq_one hθ1 (h y fun j => (hcell y hy j).trans (by norm_num)) i
    rw [cutB, h1, mulVec_zero]
  have e2 : faceFlux (fun y => (1 - θ y) • kernelMean ρ 1 (fluxField ρ q H) y) z a = 0 := by
    refine faceFlux_eq_zero a fun y hy => ?_
    rw [h y fun j => (hcell y hy j).trans (by norm_num), sub_self, zero_smul]
  simp only [partBCurrent, h0, zero_mul, neg_zero, cutShift_eq_zero hρ hθ1 h, e1, e2,
    add_zero, Pi.zero_apply]

end Deep

/-- A band with the multiplier `r - 1` vanishes on a cell on which `r = 1`. -/
theorem band_eq_zero {r : Vec d → ℝ} (hr : ContDiff ℝ ∞ r) (hr1 : ∀ y, r y ≤ 1)
    {f : Vec d → ℝ} {s : Vec d → Mat d} (hs : ∀ i, ContDiff ℝ ∞ fun y => s y i)
    {z : Fin d → ℤ} (h : ∀ y, y - intVec z ∈ closedCell d → r y = 1) :
    cellVolt (n := n) (bandVolt (fun y => r y - 1) f) z = 0 ∧
      bandCurrent (n := n) (fun y => r y - 1) s z = 0 := by
  constructor <;> funext a
  · simp only [cellVolt, bandVolt, glue_point, h _ (point_sub_mem_cell z a), sub_self, zero_mul,
      Pi.zero_apply]
  refine faceFlux_eq_zero a fun y hy => ?_
  funext i
  have hy1 := h y hy
  have hrd : DifferentiableAt ℝ (fun y => r y - 1) y :=
    (hr.differentiable (by simp) y).sub_const 1
  have hsd : ∀ j, DifferentiableAt ℝ (fun y => s y i j) y := fun j =>
    ((contDiff_pi.1 (hs i) j).differentiable (by simp)) y
  have hrow : DifferentiableAt ℝ (fun y' => ((r y' - 1) • s y') i) y :=
    differentiableAt_pi.2 fun k => by
      simpa only [Matrix.smul_apply, smul_eq_mul] using hrd.fun_mul (hsd k)
  simp only [rowDiv, divergence, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : fderiv ℝ (fun y' => ((r y' - 1) • s y') i) y (Pi.single j 1) j =
      fderiv ℝ (fun x => ((r x - 1) • s x) i j) y (Pi.single j 1) := by
    rw [fderiv_pi fun k => differentiableAt_pi.1 hrow k]
    rfl
  rw [e]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hrd (hsd j), fderiv_sub_const]
  have h0 : fderiv ℝ r y = 0 := by
    have hm : IsLocalMax r y := Filter.Eventually.of_forall fun x => by
      rw [hy1]
      exact hr1 x
    exact hm.fderiv_eq_zero
  simp only [hy1, sub_self, zero_smul, h0, smul_zero, add_zero, _root_.zero_apply]

/-! ## Costs cell by cell -/

/-- A cost from majorants on the cells where the piece does not vanish. -/
theorem hasCost_of_cells {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {Z : Finset (Fin d → ℤ)}
    (hZ : Z ⊆ cubeCells z₀ L) {N : ℝ} (hN : (Z.card : ℝ) ≤ N) {β : ℝ≥0∞}
    (h0 : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, z ∉ Z →
      centeredPrice F.U (F.field x z) (f x z) (h x z) = 0)
    {G : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (hG : ∀ z ∈ Z, Measurable (G z))
    (hGβ : ∀ z ∈ Z, ∫⁻ x, G z x ∂V.law ≤ β)
    (hle : ∀ᵐ x ∂V.law, ∀ z ∈ Z,
      ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z)) ≤ G z x) :
    HasCost V F z₀ L f h (ENNReal.ofReal N * β) := by
  refine ⟨fun x => ∑ z ∈ Z, G z x, Finset.measurable_fun_sum _ hG, ?_, ?_⟩
  · rw [lintegral_finsetSum _ hG]
    refine (Finset.sum_le_sum hGβ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hN) le_rfl
  · filter_upwards [h0, hle] with x h0 hle
    rw [← Finset.sum_subset hZ fun z hz hz' => by rw [h0 z hz hz', ENNReal.ofReal_zero]]
    exact Finset.sum_le_sum hle

end HDHC.X4
