module

public import HDHC.Proofs.Three.EllipsoidChange.Regions
public import HDHC.Proofs.Three.EllipsoidExit.Sample
public import HDHC.Proofs.Three.SmoothedVoltage.Mass
public import HDHC.Proofs.Three.SmoothedVoltage.Pointwise
public import HDHC.Proofs.Walk.AffineResolvent.Geometry
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Proofs.Walk.PairMass.Constants
public import HDHC.Statements.Walk.AreaOscillation
public import HDHC.Statements.Walk.InterpolationBounds

/-!
# The smoothing in one sample

`SmoothedVoltage.Stmt` (node AC17; Theorem `th:ac17`, steps 2, 3, 5 and the mass in step 7),
deterministic part: from the bounds of C14 and C15 on the cells near `D`, the area and interpolation
oscillations, and the bound for the mass of the receiving sample, the two estimates of
`IsCutSmoothing`.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.H10

open CompactK2 CompactK10

variable {d n : ℕ}

/-! ## Boxes and energies -/

theorem mem_box_comm {k : ℕ} {z w : Fin d → ℤ} (h : w ∈ latticeBox k z) : z ∈ latticeBox k w := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at h ⊢
  exact ⟨fun i => by have := h.2 i; omega, fun i => by have := h.1 i; omega⟩

/-- A sum over boxes counts each cell at most `(2k+1)^d` times. -/
theorem sum_box_le (k : ℕ) (N M : Finset (Fin d → ℤ)) (hNM : ∀ z ∈ N, latticeBox k z ⊆ M)
    {g : (Fin d → ℤ) → ℝ} (hg : ∀ w, 0 ≤ g w) :
    ∑ z ∈ N, ∑ w ∈ latticeBox k z, g w ≤ (2 * k + 1) ^ d * ∑ w ∈ M, g w := by
  classical
  have h1 : ∀ z ∈ N, ∑ w ∈ latticeBox k z, g w =
      ∑ w ∈ M, if w ∈ latticeBox k z then g w else 0 := by
    intro z hz
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hNM z hz)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg w)
  have h2 : (N.filter fun z => w ∈ latticeBox k z).card ≤ (2 * k + 1) ^ d := by
    rw [← WalkW7.card_latticeBox k w]
    exact Finset.card_le_card fun z hz => mem_box_comm (Finset.mem_filter.1 hz).2
  exact_mod_cast h2

theorem faceSum_nonneg' {f : Contact d n → ℝ} (h : ∀ x, 0 ≤ f x) (z : Fin d → ℤ) :
    0 ≤ faceSum z f := Finset.sum_nonneg fun _ _ => h _

section Source

variable {U c₁ κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m v f : Contact d n → ℝ} {l k : (Fin d → ℤ) → Terminal d n → ℝ} {p : Vec d}

/-- The parts of `sourceEnergy` are nonnegative and add up to it. -/
theorem sourceEnergy_parts (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, 0 ≤ m x)
    (hk : ∀ z, IsZeroTotal (k z)) (z : Fin d → ℤ) :
    0 ≤ cellE A z v ∧ 0 ≤ unitPrice U (A z)ᵀ (l z) (k z) ∧
      0 ≤ (faceSum z fun y => m y * f y ^ 2) ∧
      0 ≤ (faceSum z fun y => m y * (v y - vecDot p y.point) ^ 2) ∧ 0 ≤ vecNormSq p := by
  have hT := (IsNetworkField.transpose hA).regular z
  exact ⟨(hA.regular z).isNetwork.energy_nonneg _,
    WalkW5.unitPrice_nonneg hT.isNetwork hT.isIrreducible U (l z) (hk z),
    faceSum_nonneg' (fun x => mul_nonneg (hm x) (sq_nonneg _)) z,
    faceSum_nonneg' (fun x => mul_nonneg (hm x) (sq_nonneg _)) z, vecNormSq_nonneg p⟩

theorem sourceEnergy_nonneg (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, 0 ≤ m x) (ht : 0 < t)
    (hk : ∀ z, IsZeroTotal (k z)) (z : Fin d → ℤ) : 0 ≤ sourceEnergy U t A m v f l k p z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sourceEnergy_parts (v := v) (f := f) (l := l) (p := p)
    hA hm hk z
  have h6 := inv_nonneg.2 ht.le
  unfold sourceEnergy
  have := mul_nonneg ht.le h3
  have := mul_nonneg h6 h4
  have := mul_nonneg h6 h5
  linarith

/-- The loaded energy of a region by the source energies of the cells near it. -/
theorem loadedEnergy_le_source (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, 0 ≤ m x)
    (ht : 0 < t) (hk : ∀ z, IsZeroTotal (k z)) {O : Set (Vec d)} {M D' : Finset (Fin d → ℤ)}
    (hO : cellsMeeting O ⊆ (M : Set (Fin d → ℤ))) (hM : ∀ z ∈ M, latticeBox 1 z ⊆ D') {P : ℝ}
    (hP : ∑ z ∈ D', sourceEnergy U t A m v f l k p z ≤ P) :
    loadedEnergy U t A m v f l k O ≤ ENNReal.ofReal ((1 + 3 ^ d) * P) := by
  set T : (Fin d → ℤ) → ℝ := fun z => cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) +
    t * ∑ a, m (glue z a) * f (glue z a) ^ 2 with hT
  have hparts := fun z => sourceEnergy_parts (v := v) (f := f) (l := l) (p := p) hA hm hk z
  have h0 : ∀ z, 0 ≤ T z := fun z => by
    have h1 := (hparts z).1
    have h2 := (hparts z).2.1
    have h3 : 0 ≤ ∑ a, m (glue z a) * f (glue z a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
    have := mul_nonneg ht.le h3
    rw [hT]
    positivity
  have h1 : loadedEnergy U t A m v f l k O ≤ ENNReal.ofReal (∑ z ∈ M, T z) := by
    unfold loadedEnergy
    refine (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal (T z)) hO).trans ?_
    rw [Finset.tsum_subtype' M fun z => ENNReal.ofReal (T z),
      ← ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z]
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsub : M ⊆ D' := fun z hz => hM z hz (self_mem_latticeBox 1 z)
  have hsrc := fun z => sourceEnergy_nonneg (v := v) (f := f) (l := l) (p := p) hA hm ht hk z
  set F : (Fin d → ℤ) → ℝ := fun w => faceSum w fun y => m y * f y ^ 2 with hF
  have hF0 : ∀ w, 0 ≤ F w := fun w => (hparts w).2.2.1
  have h2 : ∀ z ∈ M, T z ≤ (cellE A z v + unitPrice U (A z)ᵀ (l z) (k z)) +
      t * ∑ w ∈ latticeBox 1 z, F w := by
    intro z _
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht.le)
    exact H4.sum_glue_le_box z le_rfl (g := fun y => m y * f y ^ 2)
      fun x => mul_nonneg (hm x) (sq_nonneg _)
  have h3 : ∑ z ∈ M, (cellE A z v + unitPrice U (A z)ᵀ (l z) (k z)) ≤ P := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hsrc z).trans hP)
    obtain ⟨-, -, h3, h4, h5⟩ := hparts z
    have h6 := inv_nonneg.2 ht.le
    have := mul_nonneg ht.le h3
    have := mul_nonneg h6 h4
    have := mul_nonneg h6 h5
    unfold sourceEnergy
    linarith
  have h4 : t * ∑ w ∈ D', F w ≤ P := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z _ => ?_).trans hP
    obtain ⟨h1', h2', -, h4', h5'⟩ := hparts z
    have h6 := inv_nonneg.2 ht.le
    have := mul_nonneg h6 h4'
    have := mul_nonneg h6 h5'
    change t * (faceSum z fun y => m y * f y ^ 2) ≤ _
    unfold sourceEnergy
    linarith
  have h5 : ∑ z ∈ M, t * ∑ w ∈ latticeBox 1 z, F w ≤ 3 ^ d * P := by
    rw [← Finset.mul_sum]
    have h6 := sum_box_le 1 M D' hM hF0
    have h7 : (((2 : ℝ) * (1 : ℕ) + 1) ^ d) = 3 ^ d := by norm_num
    rw [h7] at h6
    refine (mul_le_mul_of_nonneg_left h6 ht.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, add_mul, one_mul]
  exact add_le_add h3 h5

end Source

/-! ## The oscillation -/

/-- `eLen` as the norm of the Euclidean space. -/
def toEuc (d : ℕ) : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.toContinuousLinearMap

theorem norm_toEuc (v : Vec d) : ‖toEuc d v‖ = eLen v := rfl

/-- The constant of the oscillation bound. -/
noncomputable def oscConst (d : ℕ) (κ C₁ C₂ e₁ e₂ : ℝ) : ℝ :=
  3 * cellConst d κ C₁ C₂ ^ 2 * (supConst d * 3 ^ d + (e₁ + 2 * e₂) ^ 2 * 5 ^ d + 3 ^ d)

theorem oscConst_nonneg (d : ℕ) (κ C₁ C₂ e₁ e₂ : ℝ) : 0 ≤ oscConst d κ C₁ C₂ e₁ e₂ := by
  unfold oscConst
  have := supConst_nonneg d
  positivity

/-- The bound `ρ` of `IsCutSmoothing`: from the derivatives (C14), the oscillation at the centers
(C15) and the cell energies. -/
theorem exists_osc {A K L : Mat d} {S κ C₁ C₂ U e₁ e₂ : ℝ} {χ s : Vec d → ℝ}
    (h : CutGeom d A K L S κ C₁ C₂ χ) (hr : HasRadiusGE L 1) (hs : ContDiff ℝ ∞ s)
    (hU : 1 ≤ U) (hUS : U ≤ S ^ 2) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (v : Contact d n → ℝ)
    (E : (Fin d → ℤ) → ℝ) (hE : ∀ w, 0 ≤ E w) (N1 N2 N3 : Finset (Fin d → ℤ))
    (h12 : ∀ z ∈ N1, latticeBox 1 z ⊆ N2) (h13 : ∀ z ∈ N1, latticeBox 2 z ⊆ N3)
    (hzero : ∀ z ∉ N1, ∀ w ∈ latticeBox 1 z, ∀ y, y - intVec w ∈ closedCell d → χ y = 0)
    (hint : ∀ z ∈ N1, ∀ y, y - intVec z ∈ closedCell d →
      |interp v y - boxMean (latticeBox 2 z) v| ≤ e₁ * √(U * ∑ w ∈ latticeBox 2 z, E w))
    (harea : ∀ z ∈ N1, ∀ w ∈ latticeBox 2 z,
      |areaMean (cellVolt v w) - boxMean (latticeBox 2 z) v| ≤
        e₂ * √(U * ∑ w ∈ latticeBox 2 z, E w))
    {B14 B15 P : ℝ}
    (h14 : ∑ w ∈ N2, cellDeriv L (fun y => toEuc d (A *ᵥ vecGrad s y)) (intVec w) ≤ B14)
    (h15 : ∑ w ∈ N2, (s (intVec w) - areaMean (cellVolt v w)) ^ 2 ≤ B15)
    (hP : ∑ w ∈ N3, E w ≤ P) :
    ∃ ρ : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ ρ z) ∧ (∀ z ∉ N1, ρ z = 0) ∧
      (∑ z ∈ N1, ρ z ^ 2 ≤ oscConst d κ C₁ C₂ e₁ e₂ * (B14 / S ^ 2 + P + B15 / S ^ 4)) ∧
      ∀ z, IsCellBound K χ s v z (ρ z) := by
  classical
  have hS := h.pos
  have hU0 : 0 ≤ U := by linarith
  set f : Vec d → EuclideanSpace ℝ (Fin d) := fun y => toEuc d (A *ᵥ vecGrad s y) with hf
  have hfg := CutGeom.contDiff_grad (A := A) hs
  have hfc : ContDiff ℝ ∞ f := (toEuc d).contDiff.comp hfg
  set c : (Fin d → ℤ) → ℝ := fun w => areaMean (cellVolt v w) with hc
  set G : (Fin d → ℤ) → ℝ := fun z =>
    √(supConst d * ∑ w ∈ latticeBox 1 z, cellDeriv L f (intVec w)) with hG
  set I : (Fin d → ℤ) → ℝ := fun z =>
    (e₁ + 2 * e₂) * √(U * ∑ w ∈ latticeBox 2 z, E w) with hI
  set Δ : (Fin d → ℤ) → ℝ := fun z =>
    √(∑ w ∈ latticeBox 1 z, (s (intVec w) - c w) ^ 2) with hΔ
  set ρ : (Fin d → ℤ) → ℝ := fun z =>
    if z ∈ N1 then cellConst d κ C₁ C₂ * ((G z + I z) / S + Δ z / S ^ 2) else 0 with hρ
  have hκ0 : 0 ≤ κ := zero_le_one.trans h.one_le
  have hC := cellConst_nonneg (d := d) hκ0 h.C₁_nonneg h.C₂_nonneg
  have hG0 : ∀ z, 0 ≤ G z := fun z => Real.sqrt_nonneg _
  have hI0 : ∀ z, 0 ≤ I z := fun z => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hΔ0 : ∀ z, 0 ≤ Δ z := fun z => Real.sqrt_nonneg _
  have hρ0 : ∀ z, 0 ≤ ρ z := by
    intro z
    simp only [hρ]
    split_ifs
    · refine mul_nonneg hC (add_nonneg (div_nonneg (add_nonneg (hG0 z) (hI0 z)) hS.le)
        (div_nonneg (hΔ0 z) (sq_nonneg _)))
    · exact le_rfl
  refine ⟨ρ, hρ0, fun z hz => by simp [hρ, hz], ?_, fun z => ?_⟩
  swap
  · by_cases hz : z ∈ N1
    swap
    · rw [show ρ z = 0 by simp [hρ, hz]]
      exact isCellBound_zero K v (hzero z hz)
    rw [show ρ z = cellConst d κ C₁ C₂ * ((G z + I z) / S + Δ z / S ^ 2) by simp [hρ, hz]]
    have hE0 : 0 ≤ ∑ w ∈ latticeBox 2 z, E w := Finset.sum_nonneg fun w _ => hE w
    set q := √(U * ∑ w ∈ latticeBox 2 z, E w) with hq
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have h12' : latticeBox 1 z ⊆ latticeBox 2 z := by
      intro w hw
      simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hw ⊢
      exact ⟨fun i => by have := hw.1 i; omega, fun i => by have := hw.2 i; omega⟩
    have hzz : z ∈ latticeBox 2 z := self_mem_latticeBox 2 z
    have hIz : I z = e₁ * q + 2 * (e₂ * q) := by
      simp only [hI, ← hq]; ring
    refine h.isCellBound hs v z (fun y hy k hk j => ?_) (fun y hy => ?_) (fun w hw => ?_)
      (fun w hw => ?_)
    · obtain ⟨w, hw, hyw⟩ := exists_cell_of_bigBox hy
      have h1 := norm_sq_le_cellDeriv h.isUnit_L hr hfc hk j (mem_cellAt.2 hyw)
      have e : coordDeriv L j f y =
          toEuc d (coordDeriv L j (fun y => A *ᵥ vecGrad s y) y) :=
        coordDeriv_clm L j hfg (toEuc d) y
      rw [e, norm_toEuc] at h1
      refine Real.le_sqrt_of_sq_le (h1.trans
        (mul_le_mul_of_nonneg_left ?_ (supConst_nonneg d)))
      exact Finset.single_le_sum (f := fun w => cellDeriv L f (intVec w))
        (fun _ _ => cellDeriv_nonneg _ _ _) hw
    · have h1 := hint z hz y hy
      have h2 := harea z hz z hzz
      rw [← hq] at h1 h2
      have h3 := abs_sub_le (interp v y) (boxMean (latticeBox 2 z) v) (c z)
      rw [abs_sub_comm (boxMean _ v)] at h3
      change |interp v y - c z| ≤ I z
      rw [hIz]
      have h4 : 0 ≤ e₂ * q := mul_nonneg he₂ hq0
      change |c z - boxMean (latticeBox 2 z) v| ≤ e₂ * q at h2
      linarith
    · have h1 := harea z hz w (h12' hw)
      have h2 := harea z hz z hzz
      rw [← hq] at h1 h2
      change |c w - c z| ≤ I z
      change |c w - boxMean (latticeBox 2 z) v| ≤ e₂ * q at h1
      change |c z - boxMean (latticeBox 2 z) v| ≤ e₂ * q at h2
      have h3 := abs_sub_le (c w) (boxMean (latticeBox 2 z) v) (c z)
      rw [abs_sub_comm (boxMean _ v)] at h3
      have h4 : 0 ≤ e₁ * q := mul_nonneg he₁ hq0
      rw [hIz]
      linarith
    · refine Real.abs_le_sqrt ?_
      exact Finset.single_le_sum (f := fun w => (s (intVec w) - c w) ^ 2)
        (fun _ _ => sq_nonneg _) hw
  · have hS2 : 0 < S ^ 2 := by positivity
    have h1 : ∀ z ∈ N1, ρ z ^ 2 ≤ 3 * cellConst d κ C₁ C₂ ^ 2 *
        (G z ^ 2 / S ^ 2 + I z ^ 2 / S ^ 2 + Δ z ^ 2 / S ^ 4) := by
      intro z hz
      rw [show ρ z = cellConst d κ C₁ C₂ * ((G z + I z) / S + Δ z / S ^ 2) by simp [hρ, hz]]
      have e1 : G z ^ 2 / S ^ 2 + I z ^ 2 / S ^ 2 + Δ z ^ 2 / S ^ 4 =
          (G z / S) ^ 2 + (I z / S) ^ 2 + (Δ z / S ^ 2) ^ 2 := by
        rw [div_pow, div_pow, div_pow, ← pow_mul]
      rw [e1, mul_pow, add_div, mul_comm 3, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (G z / S - I z / S), sq_nonneg (G z / S - Δ z / S ^ 2),
        sq_nonneg (I z / S - Δ z / S ^ 2)]
    have hGs : ∑ z ∈ N1, G z ^ 2 ≤ supConst d * 3 ^ d * B14 := by
      have h2 : ∀ z, G z ^ 2 = supConst d * ∑ w ∈ latticeBox 1 z, cellDeriv L f (intVec w) :=
        fun z => Real.sq_sqrt (mul_nonneg (supConst_nonneg d)
          (Finset.sum_nonneg fun _ _ => cellDeriv_nonneg _ _ _))
      simp only [h2]
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (supConst_nonneg d)
      have h3 := sum_box_le 1 N1 N2 h12 (g := fun w => cellDeriv L f (intVec w))
        fun _ => cellDeriv_nonneg _ _ _
      have h4 : (((2 : ℝ) * (1 : ℕ) + 1) ^ d) = 3 ^ d := by norm_num
      rw [h4] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h14 (by positivity))
    have hΔs : ∑ z ∈ N1, Δ z ^ 2 ≤ 3 ^ d * B15 := by
      have h2 : ∀ z, Δ z ^ 2 = ∑ w ∈ latticeBox 1 z, (s (intVec w) - c w) ^ 2 :=
        fun z => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp only [h2]
      have h3 := sum_box_le 1 N1 N2 h12 (g := fun w => (s (intVec w) - c w) ^ 2)
        fun _ => sq_nonneg _
      have h4 : (((2 : ℝ) * (1 : ℕ) + 1) ^ d) = 3 ^ d := by norm_num
      rw [h4] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h15 (by positivity))
    have hIs : ∑ z ∈ N1, I z ^ 2 ≤ (e₁ + 2 * e₂) ^ 2 * 5 ^ d * (U * P) := by
      have h2 : ∀ z, I z ^ 2 = (e₁ + 2 * e₂) ^ 2 * U * ∑ w ∈ latticeBox 2 z, E w := by
        intro z
        simp only [hI]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hU0 (Finset.sum_nonneg fun w _ => hE w)), mul_assoc]
      simp only [h2]
      rw [← Finset.mul_sum]
      have h3 := sum_box_le 2 N1 N3 h13 (g := E) hE
      have h4 : (((2 : ℝ) * (2 : ℕ) + 1) ^ d) = 5 ^ d := by norm_num
      rw [h4] at h3
      have h5 := h3.trans (mul_le_mul_of_nonneg_left hP (by positivity))
      refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg (sq_nonneg _) hU0)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_div]
    have hB14 : 0 ≤ B14 := (Finset.sum_nonneg fun _ _ => cellDeriv_nonneg _ _ _).trans h14
    have hB15 : 0 ≤ B15 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h15
    have hP0 : 0 ≤ P := (Finset.sum_nonneg fun w _ => hE w).trans hP
    have hsup := supConst_nonneg d
    have a1 : (∑ z ∈ N1, G z ^ 2) / S ^ 2 ≤ supConst d * 3 ^ d * (B14 / S ^ 2) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hGs hS2.le
    have a2 : (∑ z ∈ N1, I z ^ 2) / S ^ 2 ≤ (e₁ + 2 * e₂) ^ 2 * 5 ^ d * P := by
      rw [div_le_iff₀ hS2]
      refine hIs.trans ?_
      rw [mul_assoc _ P]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_comm P]
      exact mul_le_mul_of_nonneg_right hUS hP0
    have a3 : (∑ z ∈ N1, Δ z ^ 2) / S ^ 4 ≤ 3 ^ d * (B15 / S ^ 4) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hΔs (by positivity)
    have hX : 0 ≤ B14 / S ^ 2 := div_nonneg hB14 hS2.le
    have hY : 0 ≤ B15 / S ^ 4 := div_nonneg hB15 (by positivity)
    unfold oscConst
    rw [mul_assoc (3 * cellConst d κ C₁ C₂ ^ 2)]
    refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add a1 a2) a3).trans ?_) (by positivity)
    set a := supConst d * 3 ^ d with ha
    set b := (e₁ + 2 * e₂) ^ 2 * 5 ^ d with hb
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
    nlinarith [mul_nonneg ha0 hP0, mul_nonneg ha0 hY, mul_nonneg hb0 hX, mul_nonneg hb0 hY,
      mul_nonneg h3d hX, mul_nonneg h3d hP0]

/-! ## The mass -/

/-- The constant of the mass bound. -/
noncomputable def massConst (d : ℕ) (Cm : ℝ) : ℝ := 2 * Cm * 3 ^ d + d / 2

/-- The mass of `χ (v̂ - p · x)` against the mass of a second sample. -/
theorem mass_bound (hd : 1 ≤ d) {χ₀ : Vec d → ℝ} (hχ : IsBump χ₀) {L : Mat d} (hL : L.PosDef)
    {t U c₁ κ₀ : ℝ} (ht : 0 < t) {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : IsNetworkField U c₁ κ₀ A H) {m m' v f : Contact d n → ℝ}
    {l k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : ∀ z, IsZeroTotal (k z)) {p : Vec d}
    (hm : ∀ x, contactArea d n ≤ m x) (hm' : ∀ x, 0 ≤ m' x) {χ : Vec d → ℝ}
    (N0 N' D' : Finset (Fin d → ℤ))
    (hχ0 : ∀ z ∉ N0, ∀ y, y - intVec z ∈ closedCell d → χ y = 0) (hχ1 : ∀ y, |χ y| ≤ 1)
    (h0 : N0 ⊆ D') (h' : ∀ w ∈ N', latticeBox 1 w ⊆ D') {mb : ℝ} (hmb0 : 0 ≤ mb)
    (hmb : ∀ z ∈ N0, faceSum z m' ≤ mb) {Cm : ℝ} (hCm : 0 ≤ Cm) {Φ : (Fin d → ℤ) → ℝ}
    (hΦ : ∀ z ∈ N0, ∀ ξ ∈ closedCell d,
      |kernelMean χ₀ L (cellStep fun y => v y - vecDot p y.point) (intVec z + ξ)| ≤ Φ z)
    (hΦs : ∑ z ∈ N0, Φ z ^ 2 ≤
      Cm * ∑ w ∈ N', areaMean (cellVolt (fun y => v y - vecDot p y.point) w) ^ 2)
    {P : ℝ} (hP : ∑ z ∈ D', sourceEnergy U t A m v f l k p z ≤ P) :
    ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun y =>
        m' y * (χ y.point * (kernelMean χ₀ L (cellStep v) y.point - vecDot p y.point)) ^ 2) ≤
      ENNReal.ofReal (mb * massConst d Cm * P) := by
  set φ : Contact d n → ℝ := fun y => v y - vecDot p y.point with hφ
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  set T : (Fin d → ℤ) → ℝ := fun z => faceSum z fun y =>
    m' y * (χ y.point * (kernelMean χ₀ L (cellStep v) y.point - vecDot p y.point)) ^ 2 with hT
  have hT0 : ∀ z, 0 ≤ T z := fun z =>
    faceSum_nonneg' (fun x => mul_nonneg (hm' x) (sq_nonneg _)) z
  have hpt : ∀ (z : Fin d → ℤ) (s : FacePlace d n),
      (Contact.point (d := d) (n := n) (z, s)) - intVec z ∈ closedCell d := by
    intro z s
    rw [Contact.point, add_sub_cancel_left]
    exact Terminal.point_mem _
  have hout : ∀ z ∉ N0, T z = 0 := by
    intro z hz
    refine Finset.sum_eq_zero fun s _ => ?_
    beta_reduce
    rw [hχ0 z hz _ (hpt z s)]
    ring
  have hsum : ∑' z, ENNReal.ofReal (T z) = ENNReal.ofReal (∑ z ∈ N0, T z) := by
    rw [tsum_eq_sum (s := N0) fun z hz => by rw [hout z hz, ENNReal.ofReal_zero],
      ENNReal.ofReal_sum_of_nonneg fun z _ => hT0 z]
  rw [hsum, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : ∀ z ∈ N0, T z ≤ mb * (2 * Φ z ^ 2 + d / 2 * vecNormSq p) := by
    intro z hz
    have h1 : ∀ s : FacePlace d n, m' (z, s) * (χ (Contact.point (d := d) (n := n) (z, s)) *
        (kernelMean χ₀ L (cellStep v) (Contact.point (d := d) (n := n) (z, s)) -
          vecDot p (Contact.point (d := d) (n := n) (z, s)))) ^ 2 ≤
        m' (z, s) * (2 * Φ z ^ 2 + d / 2 * vecNormSq p) := by
      intro s
      refine mul_le_mul_of_nonneg_left ?_ (hm' _)
      set x := (Contact.point (d := d) (n := n) (z, s)) with hx
      set δ := kernelMean χ₀ L (cellStep v) x - vecDot p x with hδ
      have h2 := abs_kernelMean_sub_le hd hχ hL v p x
      have h3 : |kernelMean χ₀ L (cellStep φ) x| ≤ Φ z := by
        have := hΦ z hz _ (hpt z s)
        rwa [← hx, add_sub_cancel] at this
      have h4 : |δ| ≤ Φ z + √d / 2 * eLen p := h2.trans (add_le_add h3 le_rfl)
      have h5 : δ ^ 2 ≤ (Φ z + √d / 2 * eLen p) ^ 2 := by
        rw [← sq_abs δ]
        exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      have h6 : (√d / 2 * eLen p) ^ 2 = d / 4 * vecNormSq p := by
        rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), vecNormSq_eq_eLen_sq]
        ring
      have h7 : (χ x * δ) ^ 2 ≤ δ ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hχ1 x))
      nlinarith [sq_nonneg (Φ z - √d / 2 * eLen p)]
    refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (hmb z hz) ?_
    have := vecNormSq_nonneg p
    positivity
  have hparts := fun z => sourceEnergy_parts (v := v) (f := f) (l := l) (p := p) hA hm0 hk z
  set F : (Fin d → ℤ) → ℝ := fun w => faceSum w fun y => m y * φ y ^ 2 with hF
  have hF0 : ∀ w, 0 ≤ F w := fun w => (hparts w).2.2.2.1
  have ht' := inv_nonneg.2 ht.le
  have hFP : t⁻¹ * ∑ w ∈ D', F w ≤ P := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z _ => ?_).trans hP
    obtain ⟨h1, h2, h3, -, h5⟩ := hparts z
    have := mul_nonneg ht.le h3
    have := mul_nonneg ht' h5
    change t⁻¹ * (faceSum z fun y => m y * (v y - vecDot p y.point) ^ 2) ≤ _
    unfold sourceEnergy
    linarith
  have hpP : ∑ _z ∈ N0, t⁻¹ * vecNormSq p ≤ P := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg h0 fun z _ _ =>
      mul_nonneg ht' (vecNormSq_nonneg p)).trans ((Finset.sum_le_sum fun z _ => ?_).trans hP)
    obtain ⟨h1, h2, h3, h4, -⟩ := hparts z
    have := mul_nonneg ht.le h3
    have := mul_nonneg ht' h4
    unfold sourceEnergy
    linarith
  have hc : ∑ w ∈ N', areaMean (cellVolt φ w) ^ 2 ≤ 3 ^ d * ∑ w ∈ D', F w := by
    have h1 : ∀ w ∈ N', areaMean (cellVolt φ w) ^ 2 ≤ ∑ w' ∈ latticeBox 1 w, F w' := by
      intro w _
      have h2 := norm_areaMean_sq_le hd (cellVolt φ w)
      rw [Real.norm_eq_abs, sq_abs] at h2
      have h3 : areaNormSq (cellVolt φ w) ≤ ∑ a, m (glue w a) * φ (glue w a) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)
      exact (h2.trans h3).trans (H4.sum_glue_le_box w le_rfl (g := fun y => m y * φ y ^ 2)
        fun x => mul_nonneg (hm0 x) (sq_nonneg _))
    refine (Finset.sum_le_sum h1).trans ?_
    have h4 := sum_box_le 1 N' D' h' hF0
    have h5 : (((2 : ℝ) * (1 : ℕ) + 1) ^ d) = 3 ^ d := by norm_num
    rwa [h5] at h4
  have hΦP : t⁻¹ * ∑ z ∈ N0, Φ z ^ 2 ≤ Cm * 3 ^ d * P := by
    have h1 := hΦs.trans (mul_le_mul_of_nonneg_left hc hCm)
    refine (mul_le_mul_of_nonneg_left h1 ht').trans ?_
    have e : t⁻¹ * (Cm * (3 ^ d * ∑ w ∈ D', F w)) = Cm * 3 ^ d * (t⁻¹ * ∑ w ∈ D', F w) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hFP (by positivity)
  have h1 : t⁻¹ * ∑ z ∈ N0, T z ≤
      mb * (2 * (t⁻¹ * ∑ z ∈ N0, Φ z ^ 2) + d / 2 * ∑ _z ∈ N0, t⁻¹ * vecNormSq p) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hz) ht').trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hmb0
  have h2 := mul_le_mul_of_nonneg_left hpP (show (0 : ℝ) ≤ d / 2 by positivity)
  unfold massConst
  linarith

end HDHC.H10
