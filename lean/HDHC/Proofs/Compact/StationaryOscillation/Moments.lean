module

public import HDHC.Proofs.Compact.SmoothedOscillation.LevelOne
public import HDHC.Proofs.Compact.StationaryOscillation.Averaging
public import HDHC.Proofs.Compact.StationaryOscillation.Facts
public import HDHC.Proofs.Walk.ConstantMono
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# Moments of the differences of the area means

Helper for `StationaryOscillation.Stmt`: the `L^3` norm of the differences of the area means of a
voltage with stationary differences, from the second moment of the cell energy and the moments of
the weights.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 IsotropicT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The area mean of `v` on the cell `u`. -/
noncomputable def areaVal (v : Sample d S → Contact d n → ℝ) (x : Sample d S) (u : Fin d → ℤ) : ℝ :=
  areaMean (cellVolt (v x) u)

theorem measurable_areaVal {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (u : Fin d → ℤ) :
    Measurable fun x => areaVal v x u := by
  unfold areaVal areaMean cellVolt
  simp only [smul_eq_mul]
  exact (Finset.measurable_sum _ fun a _ => (hv _).const_mul _).const_mul _

/-- The weight moments, uniformly in the cell. -/
theorem lqNorm_weight_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (u : Fin d → ℤ) {q : ℝ}
    (hq : 1 ≤ q) : lqNorm q (fun x => ENNReal.ofReal (E.weight (x u))) E.law ≤
      ENNReal.ofReal ((2 * K) ^ max (s.cH q) 0) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have hq0 : 0 < q := by linarith
  have h := WalkW7.lintegral_weights_rpow_le hE u hq
  refine (ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / q)).trans ?_
  have h1 : (1 : ℝ) ≤ (2 * K) ^ max (s.cH q) 0 := Real.one_le_rpow h2K (le_max_right _ _)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ 0)) (by positivity)).trans ?_)
  conv_rhs => rw [← Real.rpow_one ((2 * K) ^ max (s.cH q) 0)]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  rw [div_le_one hq0]
  exact hq

/-- The norm of a power of a sum of weights. -/
theorem lqNorm_weightSum_rpow_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K)
    (B : Finset (Fin d → ℤ)) {C q : ℝ} (hC : 1 ≤ C) (hq : 1 ≤ q) :
    lqNorm q (fun x => (∑ u ∈ B, ENNReal.ofReal (E.weight (x u))) ^ C) E.law ≤
      ((B.card : ℝ≥0∞) * ENNReal.ofReal ((2 * K) ^ max (s.cH (C * q)) 0)) ^ C := by
  have hq0 : 0 < q := by linarith
  have hC0 : 0 < C := by linarith
  have hCq : 1 ≤ C * q := one_le_mul_of_one_le_of_one_le hC hq
  have hm : ∀ u : Fin d → ℤ, Measurable fun x : Sample d S => ENNReal.ofReal (E.weight (x u)) :=
    fun u => (hE.measurable_weight.comp (measurable_pi_apply u)).ennreal_ofReal
  have h1 : lqNorm q (fun x => (∑ u ∈ B, ENNReal.ofReal (E.weight (x u))) ^ C) E.law =
      lqNorm (C * q) (fun x => ∑ u ∈ B, ENNReal.ofReal (E.weight (x u))) E.law ^ C := by
    unfold lqNorm
    simp only [← ENNReal.rpow_mul]
    congr 1
    field_simp
  rw [h1]
  refine ENNReal.rpow_le_rpow ?_ hC0.le
  refine (lqNorm_sum_le B hm hCq).trans ?_
  refine (Finset.sum_le_sum fun u _ => lqNorm_weight_le hE hK u hCq).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The `L^2` norm of the energy of any cell is that of the cell `0`. -/
theorem lqNorm_cellE (hE : E.IsEnvironment s K U) {v : Sample d S → Contact d n → ℝ}
    (hm : ∀ y, Measurable fun x => v x y) (hv : HasStationaryDiff E.law v) (w : Fin d → ℤ)
    (q : ℝ) :
    lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) w (v x))) E.law =
      lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law := by
  unfold lqNorm
  rw [W9.lintegral_cellE_comp hE hm hv w (g := fun r => ENNReal.ofReal r ^ q)
    (ENNReal.measurable_ofReal.pow_const q)]

/-- The `L^3` norm of one difference of area means. -/
noncomputable def diffBound (s : WalkConst) (K U c_A : ℝ) (N2 : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (c_A * U) ^ (1 / 2 : ℝ) *
    (2 * ENNReal.ofReal ((2 * K) ^ max (s.cH (c_A * 6)) 0)) ^ (c_A / 2) *
    (2 * N2) ^ (1 / 2 : ℝ)

theorem lqNorm_diff_le (hd : 1 ≤ d) {c₁ c_A : ℝ} (hc_A : 1 ≤ c_A)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hc₁ : s.c ≤ c₁)
    {v : Sample d S → Contact d n → ℝ} (hm : ∀ y, Measurable fun x => v x y)
    (hv : HasStationaryDiff E.law v) {N2 : ℝ≥0∞}
    (hN2 : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law ≤ N2)
    (u : Fin d → ℤ) (i : Fin d) :
    lqNorm 3 (fun x => ENNReal.ofReal
      |areaVal v x (u + Pi.single i 1) - areaVal v x u|) E.law ≤ diffBound s K U c_A N2 := by
  have h2K0 : 0 < 2 * K := by linarith
  have hc_A0 : 0 < c_A := by linarith
  set u' := u + Pi.single i 1 with hu'
  set W : Sample d S → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (E.weight (x u)) + ENNReal.ofReal (E.weight (x u')) with hW
  set En : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (E.field x) u (v x)) +
    ENNReal.ofReal (cellE (E.field x) u' (v x)) with hEn
  have hwm : ∀ z : Fin d → ℤ, Measurable fun x : Sample d S => ENNReal.ofReal (E.weight (x z)) :=
    fun z => (hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal
  have hem : ∀ z, Measurable fun x => ENNReal.ofReal (cellE (E.field x) z (v x)) := fun z =>
    (W9.measurable_cellE hE hm z).ennreal_ofReal
  have hWm : Measurable W := (hwm u).add (hwm u')
  have hEm : Measurable En := (hem u).add (hem u')
  set cu : ℝ≥0∞ := ENNReal.ofReal (c_A * U) with hcu
  -- the pointwise bound
  have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal |areaVal v x u' - areaVal v x u| ^ (3 : ℝ) ≤
      cu ^ (3 / 2 : ℝ) * (W x ^ (c_A * (3 / 2)) * En x ^ (3 / 2 : ℝ)) := by
    filter_upwards [hE.isNetworkField] with x hx
    have hx' := hx.mono_const hc₁
    have hH1 : ∀ z, 1 ≤ E.weight (x z) := hx.one_le_H
    set h : ℝ := E.weight (x u) + E.weight (x u') with hh
    have hh0 : 0 ≤ h := by linarith [hH1 u, hH1 u']
    have hU1 := hx.one_le_U
    have hce : ∀ z, 0 ≤ cellE (E.field x) z (v x) := fun z =>
      W9.cellE_nonneg (hx.regular z).isNetwork _
    have h1 : (areaVal v x u' - areaVal v x u) ^ 2 ≤
        c_A * h ^ c_A * U * ∑ z ∈ ({u, u'} : Finset (Fin d → ℤ)), cellE (E.field x) z (v x) := by
      refine sq_areaMean_step_le hd hc_A hosc hx' (v x) u i {u, u'} (fun z hz => ?_)
        fun z hz => ?_
      · have h2 := Finset.mem_Icc.1 hz
        have hi' : u' i = u i + 1 := by rw [hu', Pi.add_apply, Pi.single_eq_same]
        have hj' : ∀ j, j ≠ i → u' j = u j := fun j hj => by
          rw [hu', Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
        have hlo : ∀ j, u j ≤ z j := h2.1
        have hhi : ∀ j, z j ≤ u' j := h2.2
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_lt_of_le (hlo i) with h3 | h3
        · left
          funext j
          have h4 := hlo j
          have h5 := hhi j
          by_cases hj : j = i
          · rw [hj, h3]
          · rw [hj' j hj] at h5
            omega
        · right
          funext j
          have h4 := hlo j
          have h5 := hhi j
          by_cases hj : j = i
          · subst hj
            omega
          · rw [hj' j hj] at h5 ⊢
            omega
      · rcases Finset.mem_insert.1 hz with h2 | h2
        · subst h2
          change E.weight (x _) ≤ h
          linarith [hH1 u']
        · rw [Finset.mem_singleton] at h2
          subst h2
          change E.weight (x _) ≤ h
          linarith [hH1 u]
    have h2 : ∑ z ∈ ({u, u'} : Finset (Fin d → ℤ)), cellE (E.field x) z (v x) ≤
        cellE (E.field x) u (v x) + cellE (E.field x) u' (v x) := by
      refine (Finset.sum_pair ?_).le
      intro h3
      have h4 := congrFun h3 i
      rw [hu', Pi.add_apply, Pi.single_eq_same] at h4
      omega
    have h3 : ENNReal.ofReal |areaVal v x u' - areaVal v x u| ^ (2 : ℝ) ≤
        cu * (W x ^ c_A * En x) := by
      have h4 : ENNReal.ofReal |areaVal v x u' - areaVal v x u| ^ (2 : ℝ) =
          ENNReal.ofReal ((areaVal v x u' - areaVal v x u) ^ 2) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      have hW' : W x = ENNReal.ofReal h := by
        rw [hW, hh, ENNReal.ofReal_add (by linarith [hH1 u]) (by linarith [hH1 u'])]
      have hE' : En x = ENNReal.ofReal (cellE (E.field x) u (v x) +
          cellE (E.field x) u' (v x)) := by
        rw [hEn, ENNReal.ofReal_add (hce u) (hce u')]
      have hU0 : 0 ≤ c_A * U := by nlinarith
      rw [h4, hW', hE', hcu, ENNReal.ofReal_rpow_of_nonneg hh0 hc_A0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hh0 _), ← ENNReal.ofReal_mul hU0]
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      have h5 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg hc_A0.le (Real.rpow_nonneg hh0 c_A)) (by linarith : (0 : ℝ) ≤ U))
      exact h5.trans_eq (by ring)
    have h6 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at h6
    have h7 : (2 : ℝ) * (3 / 2) = 3 := by norm_num
    rwa [h7] at h6
  -- the integral
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h8 := ENNReal.lintegral_mul_le_Lp_mul_Lq E.law hpq
    (f := fun x => W x ^ (c_A * (3 / 2))) (g := fun x => En x ^ (3 / 2 : ℝ))
    (hWm.pow_const _).aemeasurable (hEm.pow_const _).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at h8
  have e1 : c_A * (3 / 2) * 4 = c_A * 6 := by ring
  have e2 : (3 / 2 : ℝ) * (4 / 3) = 2 := by norm_num
  have e3 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [e1, e2, e3] at h8
  have h9 : ∫⁻ x, ENNReal.ofReal |areaVal v x u' - areaVal v x u| ^ (3 : ℝ) ∂E.law ≤
      cu ^ (3 / 2 : ℝ) * ((∫⁻ x, W x ^ (c_A * 6) ∂E.law) ^ (1 / 4 : ℝ) *
        (∫⁻ x, En x ^ (2 : ℝ) ∂E.law) ^ (3 / 4 : ℝ)) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul _ (by
      exact (hWm.pow_const _).mul (hEm.pow_const _))]
    exact mul_le_mul_right h8 _
  have h10 := ENNReal.rpow_le_rpow h9 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  change (∫⁻ x, ENNReal.ofReal |areaVal v x u' - areaVal v x u| ^ (3 : ℝ) ∂E.law) ^
    (1 / 3 : ℝ) ≤ _
  refine h10.trans ?_
  have hW6 : 1 ≤ c_A * 6 := by linarith
  have h11 : (∫⁻ x, W x ^ (c_A * 6) ∂E.law) ^ (1 / 4 * (1 / 3) : ℝ) =
      lqNorm (c_A * 6) W E.law ^ (c_A / 2) := by
    unfold lqNorm
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
    ring
  have h12 : (∫⁻ x, En x ^ (2 : ℝ) ∂E.law) ^ (3 / 4 * (1 / 3) : ℝ) =
      lqNorm 2 En E.law ^ (1 / 2 : ℝ) := by
    unfold lqNorm
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h11, h12]
  have e4 : (3 / 2 : ℝ) * (1 / 3) = 1 / 2 := by norm_num
  rw [e4, diffBound, mul_assoc]
  refine mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by positivity))
    (ENNReal.rpow_le_rpow ?_ (by norm_num))) _
  · refine (lqNorm_add_le (hwm u) (hwm u') hW6).trans ?_
    rw [two_mul]
    exact add_le_add (lqNorm_weight_le hE hK u hW6) (lqNorm_weight_le hE hK u' hW6)
  · refine (lqNorm_add_le (hem u) (hem u') one_le_two).trans ?_
    rw [two_mul, lqNorm_cellE hE hm hv u, lqNorm_cellE hE hm hv u']
    exact add_le_add hN2 hN2

/-- The `L^3` norm of the box sum of the differences. -/
theorem lqNorm_boxDiff_le (hd : 1 ≤ d) {c₁ c_A : ℝ} (hc_A : 1 ≤ c_A)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hc₁ : s.c ≤ c₁)
    {v : Sample d S → Contact d n → ℝ} (hm : ∀ y, Measurable fun x => v x y)
    (hv : HasStationaryDiff E.law v) {N2 : ℝ≥0∞}
    (hN2 : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law ≤ N2)
    (J : ℕ) (w : Fin d → ℤ) :
    lqNorm 3 (fun x => ENNReal.ofReal (boxDiff (areaVal v x) J w)) E.law ≤
      ((latticeBox J w).card * d : ℕ) * diffBound s K U c_A N2 := by
  set f : (Fin d → ℤ) → Fin d → Sample d S → ℝ≥0∞ := fun u i x =>
    ENNReal.ofReal |areaVal v x (u + Pi.single i 1) - areaVal v x u| with hf
  have hfm : ∀ u i, Measurable (f u i) := fun u i =>
    (continuous_abs.measurable.comp ((measurable_areaVal hm _).sub
      (measurable_areaVal hm _))).ennreal_ofReal
  have h1 : (fun x => ENNReal.ofReal (boxDiff (areaVal v x) J w)) =
      fun x => ∑ u ∈ latticeBox J w, ∑ i, f u i x := by
    funext x
    unfold boxDiff
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _]
    exact Finset.sum_congr rfl fun u _ =>
      ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
  rw [h1]
  refine (lqNorm_sum_le _ (fun u => Finset.measurable_sum _ fun i _ => hfm u i)
    (by norm_num)).trans ?_
  have h2 : ∀ u ∈ latticeBox J w,
      lqNorm 3 (fun x => ∑ i, f u i x) E.law ≤ (d : ℝ≥0∞) * diffBound s K U c_A N2 := by
    intro u _
    refine (lqNorm_sum_le _ (hfm u) (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun i _ => lqNorm_diff_le hd hc_A hosc hE hK hc₁ hm hv hN2
      u i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end HDHC.CompactK10
