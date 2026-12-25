module

public import HDHC.Statements.Walk.AreaOscillation
public import HDHC.Proofs.Compact.SmoothedGradient.Pairing
public import HDHC.Proofs.Compact.SmoothedGradient.Geometry
public import HDHC.Proofs.Compact.SmoothedGradient.Kernel
public import HDHC.Proofs.Compact.MeanPotential.Means

/-!
# Oscillation at the lengths of level one

Helper for `SmoothedOscillation.Stmt`: when the kernel of `P_L` has a support of bounded size, `b -
P_L b` is a sum of differences of the means on neighboring cells, and `AreaOscillation` bounds each
of them. No equation is used. Also the covering of the space by the patches, and `Σ E_C(v) ≤ H₁`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 MeanPotential

variable {d n : ℕ}

/-- A function on a box of the lattice whose increments along the edges are at most `D`. -/
theorem abs_sub_le_of_edges {f : (Fin d → ℤ) → ℝ} {z : Fin d → ℤ} {m : ℕ} {D : ℝ}
    (hD : ∀ u : Fin d → ℤ, ∀ i : Fin d, u ∈ latticeBox m z → u + Pi.single i 1 ∈ latticeBox m z →
      |f (u + Pi.single i 1) - f u| ≤ D) :
    ∀ (k : ℕ) (w : Fin d → ℤ), w ∈ latticeBox m z → ∑ i, (w i - z i).natAbs = k →
      |f w - f z| ≤ k * D := by
  intro k
  induction k with
  | zero =>
    intro w _ h
    have h1 : w = z := by
      funext i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h i
        (Finset.mem_univ i)
      omega
    simp [h1]
  | succ k ih =>
    intro w hw h
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ z i := by
      by_contra hn
      push Not at hn
      rw [Finset.sum_eq_zero fun i _ => by rw [hn i, sub_self, Int.natAbs_zero]] at h
      omega
    have hw' := Finset.mem_Icc.1 hw
    set s : ℤ := if z i < w i then -1 else 1 with hs
    set w' : Fin d → ℤ := w + Pi.single i s with hw'def
    have happ : ∀ j, w' j = w j + if j = i then s else 0 := fun j => by
      rw [hw'def, Pi.add_apply, Pi.single_apply]
    have hbox : w' ∈ latticeBox m z := by
      refine Finset.mem_Icc.2 ⟨fun j => ?_, fun j => ?_⟩ <;>
      · have h1 := hw'.1 j
        have h2 := hw'.2 j
        simp only at h1 h2 ⊢
        rw [happ]
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl, hs]
          split_ifs <;> omega
        · rw [ite_eq_right hj]
          omega
    have hsum : ∑ j, (w' j - z j).natAbs = k := by
      have h1 : ∀ j, (w j - z j).natAbs = (w' j - z j).natAbs + if j = i then 1 else 0 := by
        intro j
        rw [happ]
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl, ite_eq_left rfl, hs]
          split_ifs <;> omega
        · rw [ite_eq_right hj, ite_eq_right hj, add_zero, add_zero]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)] at h
      omega
    have hedge : |f w - f w'| ≤ D := by
      by_cases hc : z i < w i
      · have h1 : w' + Pi.single i 1 = w := by
          rw [hw'def, hs, ite_eq_left hc, add_assoc, ← Pi.single_add, neg_add_cancel,
            Pi.single_zero, add_zero]
        have h2 := hD w' i hbox (by rw [h1]; exact hw)
        rwa [h1] at h2
      · have h1 : w + Pi.single i 1 = w' := by
          rw [hw'def, hs, ite_eq_right hc]
        have h2 := hD w i hw (by rw [h1]; exact hbox)
        rw [h1] at h2
        rwa [abs_sub_comm]
    have h3 := ih w' hbox hsum
    have h4 := abs_sub_le (f w) (f w') (f z)
    push_cast
    linarith

/-- The means of two neighboring cells, from `AreaOscillation`. -/
theorem sq_areaMean_step_le (hd : 1 ≤ d) {c₁ c : ℝ} (hc : 1 ≤ c)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c * h ^ c * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    {U κ₀ h : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : IsNetworkField U c₁ κ₀ A H) (v : Contact d n → ℝ) (u : Fin d → ℤ) (i : Fin d)
    (box : Finset (Fin d → ℤ)) (hbox : Finset.Icc u (u + Pi.single i 1) ⊆ box)
    (hH : ∀ z ∈ box, H z ≤ h) :
    (areaMean (cellVolt v (u + Pi.single i 1)) - areaMean (cellVolt v u)) ^ 2 ≤
      c * h ^ c * U * ∑ z ∈ box, cellE A z v := by
  have hle : u ≤ u + Pi.single i 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have humem : u ∈ Finset.Icc u (u + Pi.single i 1) := Finset.left_mem_Icc.2 hle
  have hwmem : u + Pi.single i 1 ∈ Finset.Icc u (u + Pi.single i 1) := Finset.right_mem_Icc.2 hle
  set b := areaMean (cellVolt v u) with hb
  have h1 := hosc n U κ₀ A H hA u (u + Pi.single i 1) {u} (fun j => by
      rw [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega) (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.2 humem) h
    (fun z hz => hH z (hbox hz)) v b (Or.inr ⟨u, humem, hb⟩)
  set w := u + Pi.single i 1 with hw
  have h2 : (areaMean (cellVolt v w) - b) ^ 2 ≤ areaNormSq (fun a => cellVolt v w a - b) := by
    have hω := contactArea_pos d n
    have h3 : (∑ a : Terminal d n, contactArea d n * (cellVolt v w a - b)) ^ 2 ≤
        (∑ _a : Terminal d n, contactArea d n) *
          ∑ a, contactArea d n * (cellVolt v w a - b) ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => hω.le)
        (fun _ _ => mul_nonneg hω.le (sq_nonneg _)) fun _ _ => le_of_eq (by ring)
    have h4 : ∑ a : Terminal d n, contactArea d n * (cellVolt v w a - b) =
        2 * d * (areaMean (cellVolt v w) - b) := by
      have h5 : ∑ a : Terminal d n, contactArea d n * cellVolt v w a =
          2 * d * areaMean (cellVolt v w) := by
        have hd0 : (2 * d : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          positivity
        simp only [areaMean, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h5, ← Finset.sum_mul, sum_contactArea]
    rw [sum_contactArea, h4] at h3
    have h6 : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h7 : 0 ≤ areaNormSq (fun a => cellVolt v w a - b) := areaNormSq_nonneg _
    have h8 : ∑ a : Terminal d n, contactArea d n * (cellVolt v w a - b) ^ 2 =
        areaNormSq (fun a => cellVolt v w a - b) := by
      unfold areaNormSq
      exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [h8] at h3
    have h9 : 2 * d * (areaMean (cellVolt v w) - b) ^ 2 ≤
        areaNormSq (fun a => cellVolt v w a - b) := by
      refine le_of_mul_le_mul_left ?_ (lt_of_lt_of_le one_pos h6)
      exact le_of_eq_of_le (by ring) h3
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) h6) h9
  have h9 : areaNormSq (fun a => cellVolt v w a - b) ≤
      c * h ^ c * U * ∑ z ∈ Finset.Icc u w, cellE A z v :=
    (Finset.single_le_sum (f := fun z => areaNormSq (fun a => cellVolt v z a - b))
      (fun z _ => areaNormSq_nonneg _) hwmem).trans h1
  refine (h2.trans h9).trans ?_
  have hH0 : 0 ≤ h := by
    have := (hA.one_le_H u).trans (hH u (hbox humem))
    linarith
  have hU0 : 0 ≤ U := zero_le_one.trans hA.one_le_U
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hbox
    fun z _ _ => cellE_nonneg (fun z => (hA.regular z).isNetwork) z v) ?_
  have := Real.rpow_nonneg hH0 c
  have : 0 ≤ c := zero_le_one.trans hc
  positivity

/-- `b - P_L b` at a point when `L B(0,1)` has bounded size. -/
theorem sq_cellStep_sub_kernelMean_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {R₀ : ℝ} (hR : ∀ w : Vec d, eLen (L *ᵥ w) ≤ R₀ * eLen w) (hR0 : 0 ≤ R₀)
    {v : Contact d n → ℝ} {y : Vec d} {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ (u : Fin d → ℤ) (i : Fin d), u ∈ latticeBox (⌈R₀⌉₊ + 1) (cellIndex y) →
      u + Pi.single i 1 ∈ latticeBox (⌈R₀⌉₊ + 1) (cellIndex y) →
      (areaMean (cellVolt v (u + Pi.single i 1)) - areaMean (cellVolt v u)) ^ 2 ≤ K) :
    (cellStep v y - kernelMean χ L (cellStep v) y) ^ 2 ≤
      (d * (⌈R₀⌉₊ + 1 : ℕ)) ^ 2 * K := by
  set m : ℕ := ⌈R₀⌉₊ + 1 with hm
  set b : (Fin d → ℤ) → ℝ := fun u => areaMean (cellVolt v u) with hb
  set D : ℝ := √K with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hstep' : ∀ u : Fin d → ℤ, ∀ i : Fin d, u ∈ latticeBox m (cellIndex y) →
      u + Pi.single i 1 ∈ latticeBox m (cellIndex y) → |b (u + Pi.single i 1) - b u| ≤ D :=
    fun u i h1 h2 => Real.abs_le_sqrt (hstep u i h1 h2)
  have hi : Integrable (meanKernel χ L) :=
    (contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL)
  have hi2 := integrable_meanKernel_smul hχ hL (locallyIntegrable_cellStep v) y
  simp only [smul_eq_mul] at hi2
  have e : cellStep v y - kernelMean χ L (cellStep v) y =
      ∫ h, meanKernel χ L h * (cellStep v y - cellStep v (y - h)) := by
    simp only [mul_sub]
    rw [integral_sub (hi.mul_const _) hi2, integral_mul_const, integral_meanKernel hχ hL, one_mul,
      kernelMean_eq_integral]
    rfl
  have hbound : ‖∫ h, meanKernel χ L h * (cellStep v y - cellStep v (y - h))‖ ≤
      ∫ h, meanKernel χ L h * (d * m * D) := by
    refine norm_integral_le_of_norm_le (hi.mul_const _) (Filter.Eventually.of_forall fun h => ?_)
    rw [norm_mul, Real.norm_of_nonneg (meanKernel_nonneg hχ hL h)]
    by_cases h0 : meanKernel χ L h = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (meanKernel_nonneg hχ hL h)
    have h1 : L⁻¹ *ᵥ h ∈ tsupport χ := by
      refine subset_tsupport χ fun h' => h0 ?_
      simp [meanKernel, h']
    obtain ⟨w, hw, h2⟩ := hχ.support h1
    rw [one_mulVec, zero_add] at h2
    have h3 : L *ᵥ w = h := by
      rw [← h2, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL.det_pos.ne'), one_mulVec]
    have h4 : eLen w < 1 := by
      rw [eLen_lt_iff zero_le_one, one_pow]; exact hw
    have h5 : eLen h ≤ R₀ := by
      rw [← h3]
      exact (hR w).trans (mul_le_of_le_one_right hR0 h4.le)
    have hbox : cellIndex (y - h) ∈ latticeBox m (cellIndex y) := by
      have h6 : ∀ i, |h i| ≤ (⌈R₀⌉₊ : ℝ) := fun i =>
        ((abs_apply_le_eLen h i).trans h5).trans (Nat.le_ceil R₀)
      refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
      · have h7 := abs_le.1 (h6 i)
        have h8 : ⌊y i + 1 / 2⌋ - (m : ℤ) ≤ ⌊(y - h) i + 1 / 2⌋ := by
          rw [Int.le_floor]
          have h9 := Int.floor_le (y i + 1 / 2)
          rw [hm, Pi.sub_apply]
          push_cast
          linarith [h7.2]
        exact h8
      · have h7 := abs_le.1 (h6 i)
        have h8 : ⌊(y - h) i + 1 / 2⌋ ≤ ⌊y i + 1 / 2⌋ + (m : ℤ) := by
          rw [Int.floor_le_iff]
          have h9 := Int.lt_floor_add_one (y i + 1 / 2)
          rw [hm, Pi.sub_apply]
          push_cast
          linarith [h7.1]
        exact h8
    have h10 := abs_sub_le_of_edges hstep' _ _ hbox rfl
    have h11 : ∑ i, (cellIndex (y - h) i - cellIndex y i).natAbs ≤ d * m := by
      have h12 : ∀ i, (cellIndex (y - h) i - cellIndex y i).natAbs ≤ m := by
        intro i
        have h13 := Finset.mem_Icc.1 hbox
        have h14 := h13.1 i
        have h15 := h13.2 i
        simp only at h14 h15
        omega
      refine (Finset.sum_le_sum fun i _ => h12 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine h10.trans (mul_le_mul_of_nonneg_right ?_ hD0)
    exact_mod_cast h11
  rw [← e, integral_mul_const, integral_meanKernel hχ hL, one_mul, Real.norm_eq_abs] at hbound
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, mul_pow, hD, Real.sq_sqrt hK] at h1
  exact_mod_cast h1

/-- Every point lies in a patch, even in the patch with half the radius. -/
theorem exists_mem_patch (hd : 1 ≤ d) {L : Mat d} (hL : L.det ≠ 0) (y : Vec d) :
    ∃ k : Fin d → ℤ, y ∈ ellipsoid (patchCenter L k) ((1 : ℝ) • L) := by
  have hmesh := patchMesh_pos hd
  set k : Fin d → ℤ := fun i => round ((patchMesh d)⁻¹ * (L⁻¹ *ᵥ y) i) with hk
  refine ⟨k, ?_⟩
  rw [mem_ellipsoid_smul_iff hL one_pos, inv_mulVec_sub_patchCenter hL]
  set t : Vec d := (patchMesh d)⁻¹ • (L⁻¹ *ᵥ y) - intVec k with ht
  have h1 : t ∈ closedCell d := by
    intro i
    have h2 := abs_sub_round ((patchMesh d)⁻¹ * (L⁻¹ *ᵥ y) i)
    exact h2
  have h2 : L⁻¹ *ᵥ y - patchMesh d • intVec k = patchMesh d • t := by
    rw [ht, smul_sub, smul_smul, mul_inv_cancel₀ hmesh.ne', one_smul]
  rw [h2, eLen_smul, abs_of_pos hmesh]
  have h3 := eLen_le_of_mem_closedCell h1
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h4 : patchMesh d * (√d / 2) < 1 := by
    have h5 : patchMesh d = (4 * √d)⁻¹ := rfl
    have h6 : patchMesh d * (√d / 2) = 1 / 8 := by
      rw [h5]; field_simp; ring
    rw [h6]; norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 hmesh.le) h4

/-- A cell of the box of side `m` about the cell of `y` is close to `y`. -/
theorem eLen_intVec_sub_le {y : Vec d} {m : ℕ} {u : Fin d → ℤ}
    (hu : u ∈ latticeBox m (cellIndex y)) : eLen (intVec u - y) ≤ √d * (m + 1) := by
  have h1 : ∀ i, |(intVec u - y) i| ≤ m + 1 / 2 := by
    intro i
    have h2 := Finset.mem_Icc.1 hu
    have h5 : ((cellIndex y i : ℝ)) - m ≤ u i := by exact_mod_cast h2.1 i
    have h6 : (u i : ℝ) ≤ cellIndex y i + m := by exact_mod_cast h2.2 i
    have h7 : ((cellIndex y i : ℝ)) ≤ y i + 1 / 2 := Int.floor_le (y i + 1 / 2)
    have h8 : y i + 1 / 2 < (cellIndex y i : ℝ) + 1 := Int.lt_floor_add_one (y i + 1 / 2)
    rw [Pi.sub_apply, abs_le]
    change -(m + 1 / 2 : ℝ) ≤ u i - y i ∧ (u i : ℝ) - y i ≤ m + 1 / 2
    constructor <;> linarith
  have h9 : eLen (intVec u - y) ≤ √d * (m + 1 / 2) := by
    have h10 : vecNormSq (intVec u - y) ≤ d * (m + 1 / 2) ^ 2 := by
      have h11 : ∀ i, (intVec u - y) i * (intVec u - y) i ≤ (m + 1 / 2) ^ 2 := by
        intro i
        have h12 := pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
        rwa [sq_abs, sq ((intVec u - y) i)] at h12
      unfold vecNormSq vecDot
      refine (Finset.sum_le_sum fun i _ => h11 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [eLen_le_iff (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact h10
  exact h9.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))

/-- The energies alone are at most `H₁`. -/
theorem tsum_cellE_le_loadedEnergy {U t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    (hn : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z)) (ht : 0 ≤ t)
    {m v f : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x) {l k : (Fin d → ℤ) → Terminal d n → ℝ}
    (hk : ∀ z, IsZeroTotal (k z)) (O : Set (Vec d)) :
    ∑' z : cellsMeeting O, ENNReal.ofReal (cellE A z v) ≤ loadedEnergy U t A m v f l k O := by
  refine ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal ?_
  have h1 := unitPrice_nonneg (hn z).transpose (hi z).transpose U (l z) (hk z)
  have h2 : 0 ≤ t * ∑ a, m (glue z a) * f (glue z a) ^ 2 :=
    mul_nonneg ht (Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _))
  linarith

end HDHC.CompactK10
