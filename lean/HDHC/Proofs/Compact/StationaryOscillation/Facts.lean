module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Compact.SmoothedGradient.Kernel
public import HDHC.Proofs.Compact.SmoothedOscillation.LevelOne
public import HDHC.Proofs.Compact.SmoothedOscillation.Smoothing

/-!
# Facts on one sample for the oscillation of stationary solutions

Helper for `StationaryOscillation.Stmt`: shifts of the step function `b`, the box sum of its
differences, and the bounds of `b - P_L b` and of `∇P_L b` by the oscillation of `b`.
-/

@[expose] public section

open MeasureTheory Matrix Metric
open scoped ENNReal NNReal ContDiff

namespace HDHC.CompactK10

open CompactK2 MeanPotential

variable {d n : ℕ}

/-! ## Shifts -/

/-- If `w` is `v` moved by `a`, up to a constant `k`, then so is its step function. -/
theorem cellStep_shift (hd : 1 ≤ d) {v w : Contact d n → ℝ} {a : Fin d → ℤ} {k : ℝ}
    (h : ∀ y : Contact d n, w y = v (y.1 + a, y.2) - k) (y : Vec d) :
    cellStep w y = cellStep v (y + intVec a) - k := by
  have hi : cellIndex (y + intVec a) = cellIndex y + a := by
    funext i
    have h1 : (y + intVec a) i + 1 / 2 = (y i + 1 / 2) + (a i : ℝ) := by
      change y i + (a i : ℝ) + 1 / 2 = y i + 1 / 2 + (a i : ℝ)
      ring
    change ⌊(y + intVec a) i + 1 / 2⌋ = ⌊y i + 1 / 2⌋ + a i
    rw [h1, Int.floor_add_intCast]
  have hg : ∀ c : Terminal d n,
      ((glue (cellIndex y) c).1 + a, (glue (cellIndex y) c).2) = glue (cellIndex y + a) c := by
    intro c
    refine Prod.ext ?_ rfl
    simp only [glue]
    split_ifs
    · rfl
    · abel
  have h2 : cellVolt w (cellIndex y) =
      fun c => cellVolt v (cellIndex y + a) c - (fun _ => k) c := by
    funext c
    simp only [cellVolt, h, hg]
  unfold cellStep
  rw [hi, h2, areaMean_sub, areaMean_const hd]

/-- The same for the mean and its gradient. -/
theorem kernelMean_shift (hd : 1 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {v w : Contact d n → ℝ} {a : Fin d → ℤ} {k : ℝ}
    (h : ∀ y : Contact d n, w y = v (y.1 + a, y.2) - k) :
    (∀ y, kernelMean χ L (cellStep w) y = kernelMean χ L (cellStep v) (y + intVec a) - k) ∧
      ∀ y, vecGrad (kernelMean χ L (cellStep w)) y =
        vecGrad (kernelMean χ L (cellStep v)) (y + intVec a) := by
  have h1 : ∀ y, kernelMean χ L (cellStep w) y =
      kernelMean χ L (cellStep v) (y + intVec a) - k := by
    intro y
    have hi := integrable_meanKernel_smul hχ hL (locallyIntegrable_cellStep v) (y + intVec a)
    have hc : Integrable fun t => meanKernel χ L t * k :=
      ((contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL)).mul_const k
    rw [kernelMean_eq_integral, kernelMean_eq_integral]
    have h2 : ∀ t, meanKernel χ L t • cellStep w (y - t) =
        meanKernel χ L t • cellStep v (y + intVec a - t) - meanKernel χ L t * k := by
      intro t
      rw [cellStep_shift hd h, sub_add_eq_add_sub]
      simp only [smul_eq_mul]
      ring
    simp only [h2]
    rw [integral_sub hi hc, integral_mul_const, integral_meanKernel hχ hL, one_mul]
  refine ⟨h1, fun y => ?_⟩
  funext i
  have h3 : kernelMean χ L (cellStep w) =
      fun y => kernelMean χ L (cellStep v) (y + intVec a) - k := funext h1
  unfold vecGrad
  rw [h3, fderiv_sub_const, fderiv_comp_add_right]

/-! ## The box sum of the differences -/

/-- The sum of the absolute differences of `β` along the edges that start in the box. -/
def boxDiff (β : (Fin d → ℤ) → ℝ) (J : ℕ) (w : Fin d → ℤ) : ℝ :=
  ∑ u ∈ latticeBox J w, ∑ i : Fin d, |β (u + Pi.single i 1) - β u|

theorem boxDiff_nonneg (β : (Fin d → ℤ) → ℝ) (J : ℕ) (w : Fin d → ℤ) : 0 ≤ boxDiff β J w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_sub_le_boxDiff (β : (Fin d → ℤ) → ℝ) {J : ℕ} {w u u' : Fin d → ℤ}
    (hu : u ∈ latticeBox J w) (hu' : u' ∈ latticeBox J w) :
    |β u' - β u| ≤ (d * (2 * J) : ℕ) * boxDiff β J w := by
  have hstep : ∀ z : Fin d → ℤ, ∀ i : Fin d, z ∈ latticeBox J w →
      z + Pi.single i 1 ∈ latticeBox J w → |β (z + Pi.single i 1) - β z| ≤ boxDiff β J w := by
    intro z i hz _
    have h2 : |β (z + Pi.single i 1) - β z| ≤
        ∑ j : Fin d, |β (z + Pi.single j 1) - β z| :=
      Finset.single_le_sum (f := fun j => |β (z + Pi.single j 1) - β z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    refine h2.trans ?_
    exact Finset.single_le_sum (s := latticeBox J w)
      (f := fun u => ∑ j : Fin d, |β (u + Pi.single j 1) - β u|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hz
  have hfar : ∀ v ∈ latticeBox J w, |β v - β w| ≤ (d * J : ℕ) * boxDiff β J w := by
    intro v hv
    refine (abs_sub_le_of_edges hstep _ v hv rfl).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (boxDiff_nonneg β J w))
    have h2 := Finset.mem_Icc.1 hv
    refine (Finset.sum_le_sum (g := fun _ => J) fun i _ => ?_).trans_eq ?_
    · have h4 := h2.1 i
      have h5 := h2.2 i
      simp only at h4 h5
      omega
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 := abs_sub_le (β u') (β w) (β u)
  rw [abs_sub_comm (β w) (β u)] at h1
  refine h1.trans ((add_le_add (hfar u' hu') (hfar u hu)).trans_eq ?_)
  push_cast
  ring

/-! ## The kernel -/

theorem norm_le_one_of_ne_zero {χ : Vec d → ℝ} (hχ : IsBump χ) {q : Vec d} (h : χ q ≠ 0) :
    ‖q‖ ≤ 1 := by
  obtain ⟨w, hw, hq⟩ := hχ.support (subset_tsupport _ h)
  rw [hq, zero_add, one_mulVec, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : w i * w i ≤ vecNormSq w :=
    Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- `b - P_L b` and the derivatives of `P_L b` along the columns of `L` are bounded by the
oscillation of `b` near the point. -/
theorem kernel_bounds {χ : Vec d → ℝ} (hχ : IsBump χ) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ (n : ℕ) (v : Contact d n → ℝ) (L : Mat d), L.PosDef →
      ∀ (y : Vec d) (T : ℝ),
      (∀ q : Vec d, ‖q‖ ≤ 2 → |cellStep v (y - L *ᵥ q) - cellStep v y| ≤ T) →
      |cellStep v y - kernelMean χ L (cellStep v) y| ≤ T ∧
        ∀ i, |fderiv ℝ (kernelMean χ L (cellStep v)) y (L *ᵥ Pi.single i 1)| ≤ Cχ * T := by
  have hχs := hasCompactSupport_bump hχ
  obtain ⟨Lχ, hLχ⟩ := (hχ.contDiff.of_le
    (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by
      exact_mod_cast le_top)).lipschitzWith_of_hasCompactSupport hχs one_ne_zero
  refine ⟨Lχ * 4 ^ d, by positivity, fun n v L hL y T hT => ?_⟩
  have hdet : L.det ≠ 0 := hL.det_pos.ne'
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hdet
  have hT0 : 0 ≤ T := by
    have h := hT 0 (by simp)
    exact (abs_nonneg _).trans h
  set b := cellStep v with hb
  have hbl : LocallyIntegrable b := locallyIntegrable_cellStep v
  have hKc := (contDiff_meanKernel hχ.contDiff L).continuous
  have hKs := hasCompactSupport_meanKernel hχs hL
  have hKi : Integrable (meanKernel χ L) := hKc.integrable_of_hasCompactSupport hKs
  have hinv : ∀ t : Vec d, L *ᵥ (L⁻¹ *ᵥ t) = t := fun t => by
    rw [mulVec_mulVec, mul_nonsing_inv L hu, one_mulVec]
  have hinv' : ∀ q : Vec d, L⁻¹ *ᵥ (L *ᵥ q) = q := fun q => by
    rw [mulVec_mulVec, nonsing_inv_mul L hu, one_mulVec]
  constructor
  · have h1 := integrable_meanKernel_smul hχ hL hbl y
    have h2 : kernelMean χ L b y - b y = ∫ t, meanKernel χ L t * (b (y - t) - b y) := by
      have h3 : ∀ t, meanKernel χ L t * (b (y - t) - b y) =
          meanKernel χ L t • b (y - t) - meanKernel χ L t * b y := by
        intro t
        rw [smul_eq_mul]
        ring
      simp only [h3]
      rw [integral_sub h1 (hKi.mul_const _), integral_mul_const, integral_meanKernel hχ hL,
        one_mul, kernelMean_eq_integral]
    have h4 : ∀ t, ‖meanKernel χ L t * (b (y - t) - b y)‖ ≤ meanKernel χ L t * T := by
      intro t
      rw [norm_mul, Real.norm_of_nonneg (meanKernel_nonneg hχ hL t)]
      by_cases h0 : meanKernel χ L t = 0
      · rw [h0, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (meanKernel_nonneg hχ hL t)
      have h5 : χ (L⁻¹ *ᵥ t) ≠ 0 := fun h => h0 (by simp [meanKernel, h])
      have h6 := hT (L⁻¹ *ᵥ t) ((norm_le_one_of_ne_zero hχ h5).trans one_le_two)
      rwa [hinv] at h6
    have h7 := norm_integral_le_of_norm_le (hKi.mul_const T) (Filter.Eventually.of_forall h4)
    rw [integral_mul_const, integral_meanKernel hχ hL, one_mul, ← h2, Real.norm_eq_abs,
      abs_sub_comm] at h7
    exact h7
  · intro i
    set e : Vec d := Pi.single i 1 with he
    have he1 : ‖e‖ ≤ 1 := by
      rw [he, Pi.norm_single]
      simp
    set F := kernelMean χ L b with hF
    have hFd : Differentiable ℝ F :=
      (MeanPotential.contDiff_kernelMean hχ hL hbl).differentiable (by simp)
    have hder : HasDerivAt (fun s : ℝ => F (y + s • (L *ᵥ e))) (fderiv ℝ F y (L *ᵥ e)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => y + s • (L *ᵥ e)) (L *ᵥ e) 0 := by
        have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (L *ᵥ e)).const_add y
        simpa using h2
      have h3 : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • (L *ᵥ e)) := by
        rw [zero_smul, add_zero]
        exact (hFd y).hasFDerivAt
      exact h3.comp_hasDerivAt 0 h1
    set B : Set (Vec d) := Matrix.toLin' L '' closedBall 0 2 with hB
    have hBm : MeasurableSet B :=
      ((isCompact_closedBall (0 : Vec d) 2).image
        (Matrix.toLin' L).continuous_of_finiteDimensional).measurableSet
    have hBv : volume.real B = L.det * 4 ^ d := by
      rw [measureReal_def, hB, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
        abs_of_pos hL.det_pos, Real.volume_pi_closedBall _ zero_le_two, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.det_pos.le,
        ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hlip : ∀ s : ℝ, |s| ≤ 1 →
        |F (y + s • (L *ᵥ e)) - F y| ≤ Lχ * 4 ^ d * T * |s| := by
      intro s hs
      set h : Vec d := s • (L *ᵥ e) with hh
      have h1 := integrable_meanKernel_smul hχ hL hbl y
      have h2 := (integrable_meanKernel_smul hχ hL hbl (y + h)).comp_add_right h
      have h3 : Integrable fun t => meanKernel χ L (t + h) := hKi.comp_add_right h
      have h4 : F (y + h) = ∫ t, meanKernel χ L (t + h) • b (y - t) := by
        rw [hF, kernelMean_eq_integral,
          ← integral_add_right_eq_self (fun t => meanKernel χ L t • b (y + h - t)) h]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        have : y + h - (t + h) = y - t := by abel
        simp only [this]
      have h5 : Integrable fun t => meanKernel χ L (t + h) • b (y - t) := by
        refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
        have : y + h - (t + h) = y - t := by abel
        simp only [this]
      have h6 : F (y + h) - F y =
          ∫ t, (meanKernel χ L (t + h) - meanKernel χ L t) * (b (y - t) - b y) := by
        have h7 : ∀ t, (meanKernel χ L (t + h) - meanKernel χ L t) * (b (y - t) - b y) =
            (meanKernel χ L (t + h) • b (y - t) - meanKernel χ L t • b (y - t)) -
              (meanKernel χ L (t + h) - meanKernel χ L t) * b y := by
          intro t
          simp only [smul_eq_mul]
          ring
        have h8 : ∫ t, (meanKernel χ L (t + h) - meanKernel χ L t) * b y = 0 := by
          rw [integral_mul_const, integral_sub h3 hKi, integral_add_right_eq_self
            (fun t => meanKernel χ L t) h, sub_self, zero_mul]
        simp only [h7]
        rw [integral_sub (by exact h5.sub h1) (by exact (h3.sub hKi).mul_const _),
          integral_sub h5 h1, h8, sub_zero, h4, hF, kernelMean_eq_integral]
      have h9 : ∀ t, ‖(meanKernel χ L (t + h) - meanKernel χ L t) * (b (y - t) - b y)‖ ≤
          B.indicator (fun _ => L.det⁻¹ * (Lχ * |s|) * T) t := by
        intro t
        have hsh : L⁻¹ *ᵥ (t + h) = L⁻¹ *ᵥ t + s • e := by
          rw [hh, mulVec_add, mulVec_smul, hinv']
        have hse : ‖s • e‖ ≤ |s| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) he1
        by_cases ht : t ∈ B
        · rw [Set.indicator_of_mem ht, norm_mul]
          have h10 : ‖meanKernel χ L (t + h) - meanKernel χ L t‖ ≤ L.det⁻¹ * (Lχ * |s|) := by
            unfold meanKernel
            rw [← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hL.det_pos.le), hsh]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hL.det_pos.le)
            refine (hLχ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ Lχ.2)
            rwa [add_sub_cancel_left]
          have h11 : ‖b (y - t) - b y‖ ≤ T := by
            obtain ⟨q, hq, rfl⟩ := ht
            rw [toLin'_apply]
            exact hT q (mem_closedBall_zero_iff.1 hq)
          have : 0 ≤ L.det⁻¹ := inv_nonneg.2 hL.det_pos.le
          exact mul_le_mul h10 h11 (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem ht]
          have h10 : 2 < ‖L⁻¹ *ᵥ t‖ := by
            refine lt_of_not_ge fun hle => ht ⟨L⁻¹ *ᵥ t, mem_closedBall_zero_iff.2 hle, ?_⟩
            rw [toLin'_apply, hinv]
          have h11 : χ (L⁻¹ *ᵥ t) = 0 := by
            by_contra h12
            have := norm_le_one_of_ne_zero hχ h12
            linarith
          have h13 : χ (L⁻¹ *ᵥ (t + h)) = 0 := by
            by_contra h12
            have h14 := norm_le_one_of_ne_zero hχ h12
            rw [hsh] at h14
            have h15 := norm_sub_le (L⁻¹ *ᵥ t + s • e) (s • e)
            rw [add_sub_cancel_right] at h15
            linarith
          have h16 : meanKernel χ L (t + h) - meanKernel χ L t = 0 := by
            simp only [meanKernel, h11, h13, mul_zero, sub_zero]
          rw [h16, zero_mul, norm_zero]
      have h17 : Integrable (B.indicator fun _ => L.det⁻¹ * (Lχ * |s|) * T) := by
        rw [integrable_indicator_iff hBm]
        refine integrableOn_const ?_
        exact ((isCompact_closedBall (0 : Vec d) 2).image
          (Matrix.toLin' L).continuous_of_finiteDimensional).measure_lt_top.ne
      have h18 := norm_integral_le_of_norm_le h17 (Filter.Eventually.of_forall h9)
      rw [integral_indicator_const _ hBm, ← h6, Real.norm_eq_abs, hBv, smul_eq_mul] at h18
      refine h18.trans_eq ?_
      field_simp
    have h19 := hder.le_of_lip' (C := Lχ * 4 ^ d * T) (by positivity) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hlip s hs.le)
    rwa [Real.norm_eq_abs] at h19

/-! ## The segment -/

/-- `(A ∇F)_i` is the derivative along the `i`-th column of a symmetric `A`. -/
theorem mulVec_vecGrad_apply {A : Mat d} (hA : Aᵀ = A) (F : Vec d → ℝ) (y : Vec d) (i : Fin d) :
    (A *ᵥ vecGrad F y) i = fderiv ℝ F y (A *ᵥ Pi.single i 1) := by
  have h1 : A *ᵥ Pi.single i 1 = ∑ j, A j i • (Pi.single j 1 : Vec d) := by
    rw [mulVec_single_one]
    funext k
    rw [Finset.sum_apply]
    simp [Pi.single_apply, Matrix.col_apply]
  rw [h1, map_sum]
  change ∑ j, A i j * fderiv ℝ F y (Pi.single j 1) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : A i j = A j i := by
    conv_lhs => rw [← hA]
    rfl
  rw [map_smul, smul_eq_mul, h2]

/-- The increase of a smooth function along the segment from `0` to `z`. -/
theorem sq_sub_le_segment {A : Mat d} (hA : Aᵀ = A) (hdet : A.det ≠ 0) {F : Vec d → ℝ}
    (hF : ContDiff ℝ ∞ F) {z : Vec d} {r : ℝ} (hr : 0 ≤ r) (hz : eLen (A⁻¹ *ᵥ z) ≤ r) :
    ENNReal.ofReal ((F z - F 0) ^ 2) ≤ ENNReal.ofReal (r ^ 2) *
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (vecNormSq (A *ᵥ vecGrad F (s • z))) := by
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hd1 : Continuous fun s : ℝ => fderiv ℝ F (s • z) z :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  have h1 : F z - F 0 = ∫ s in Set.Icc (0 : ℝ) 1, fderiv ℝ F (s • z) z := by
    have h2 : ∀ s : ℝ, HasDerivAt (fun s => F (s • z)) (fderiv ℝ F (s • z) z) s := by
      intro s
      have h3 : HasDerivAt (fun s : ℝ => s • z) z s := by
        simpa using (hasDerivAt_id s).smul_const z
      exact ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h3
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => h2 s) (hd1.intervalIntegrable _ _)
    rw [one_smul, zero_smul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at h4
    exact h4.symm
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (√(vecNormSq (A *ᵥ vecGrad F (s • z)))) with hg
  have hgm : Measurable g := by
    have h5 : ∀ i, Continuous fun s : ℝ => vecGrad F (s • z) i := fun i =>
      ((hF.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have h6 : Continuous fun s : ℝ => vecGrad F (s • z) := continuous_pi h5
    have h7 : Continuous fun s : ℝ => A *ᵥ vecGrad F (s • z) :=
      (Matrix.mulVecLin A).continuous_of_finiteDimensional.comp h6
    have h8 : Continuous fun s : ℝ => vecNormSq (A *ᵥ vecGrad F (s • z)) := by
      change Continuous fun s : ℝ => ∑ i, (A *ᵥ vecGrad F (s • z)) i *
        (A *ᵥ vecGrad F (s • z)) i
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp h7).mul ((continuous_apply i).comp h7)
    exact (Real.continuous_sqrt.comp h8).measurable.ennreal_ofReal
  have h9 : ∀ s : ℝ, ENNReal.ofReal |fderiv ℝ F (s • z) z| ≤ ENNReal.ofReal r * g s := by
    intro s
    have h10 : fderiv ℝ F (s • z) z = vecDot z (vecGrad F (s • z)) := by
      have h11 : z = ∑ i, z i • (Pi.single i 1 : Vec d) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => arg 2; rw [h11]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
    rw [hg, ← ENNReal.ofReal_mul hr, h10]
    refine ENNReal.ofReal_le_ofReal ((abs_vecDot_le_of_symm hA hdet _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [vecNormSq_eq_eLen_sq, Real.sqrt_sq (eLen_nonneg _)]
    exact hz
  have h12 : ENNReal.ofReal |F z - F 0| ≤ ENNReal.ofReal r * ∫⁻ s, g s ∂ν := by
    rw [← lintegral_const_mul _ hgm, h1, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact h9 s
  have h13 : ENNReal.ofReal ((F z - F 0) ^ 2) = ENNReal.ofReal |F z - F 0| ^ 2 := by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h13, ENNReal.ofReal_pow hr]
  refine (pow_le_pow_left' h12 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ((sq_lintegral_le ν hgm.aemeasurable).trans_eq ?_) _
  refine lintegral_congr fun s => ?_
  have h14 : 0 ≤ vecNormSq (A *ᵥ vecGrad F (s • z)) := by
    rw [vecNormSq_eq_eLen_sq]
    positivity
  rw [hg, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h14]

end HDHC.CompactK10
