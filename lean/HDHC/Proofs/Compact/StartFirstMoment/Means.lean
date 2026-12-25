module

public import HDHC.Proofs.Compact.StartFirstMoment.Averages
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Means at an isotropic length against the box average

Helpers for node C12. On the closed cell of `z` the mean at the length `l ≥ 1` of a field and its
derivatives are bounded by the average of the field over a box of size `2 l` around `z`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff Convolution

namespace HDHC.K9

variable {d : ℕ}

theorem norm_single_one_le (i : Fin d) : ‖(Pi.single i 1 : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : j = i <;> simp [h]

/-! ## The box average -/

/-- The normalized Lebesgue measure on the box of size `2 l`. -/
noncomputable def boxMeasure (d : ℕ) (l : ℝ) : Measure (Vec d) :=
  (volume (Metric.closedBall (0 : Vec d) (2 * l)))⁻¹ •
    volume.restrict (Metric.closedBall (0 : Vec d) (2 * l))

/-- The average of `G` over the box around `p`. -/
noncomputable def boxAvg (l : ℝ) (G : Vec d → ℝ≥0∞) (p : Vec d) : ℝ≥0∞ :=
  ∫⁻ w, G (p - w) ∂boxMeasure d l

theorem volume_box {l : ℝ} (hl : 0 < l) :
    volume (Metric.closedBall (0 : Vec d) (2 * l)) = ENNReal.ofReal ((4 * l) ^ d) := by
  rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
  congr 2
  ring

theorem isProbabilityMeasure_boxMeasure {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (boxMeasure d l) := by
  have h0 : volume (Metric.closedBall (0 : Vec d) (2 * l)) ≠ 0 := by
    rw [volume_box hl, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have ht : volume (Metric.closedBall (0 : Vec d) (2 * l)) ≠ (⊤ : ℝ≥0∞) := by
    rw [volume_box hl]; exact ENNReal.ofReal_ne_top
  refine ⟨?_⟩
  rw [boxMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]

instance (l : ℝ) : SFinite (boxMeasure d l) := by
  unfold boxMeasure; infer_instance

theorem measurable_boxAvg (l : ℝ) {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    Measurable fun q : Ω × Vec d => boxAvg l (G q.1) q.2 := by
  have h2 : Measurable fun r : (Ω × Vec d) × Vec d => (r.1.1, r.1.2 - r.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have h : Measurable fun r : (Ω × Vec d) × Vec d => G r.1.1 (r.1.2 - r.2) := hG.comp h2
  exact h.lintegral_prod_right'

/-! ## A kernel at the length `l` -/

theorem enorm_sq_integral_kernel_le {l B : ℝ} (hl : 1 ≤ l) (hB : 0 ≤ B) {k : Vec d → ℝ}
    (hk : ∀ t, |k t| ≤ B * (l ^ d)⁻¹) (hsupp : ∀ t, k t ≠ 0 → ‖t‖ ≤ l) {g : Vec d → ℝ}
    (hg : Measurable g) {G : Vec d → ℝ≥0∞} (hgG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖g y‖ₑ ^ 2 ≤
      G y)
    (z : Vec d) {h : Vec d} (hh : ‖h‖ ≤ 1 / 2) :
    ‖∫ t, k t * g (z + h - t)‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 ^ d * B) ^ 2) * boxAvg l G z := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have := isProbabilityMeasure_boxMeasure (d := d) hl0
  set Bx := Metric.closedBall (0 : Vec d) (2 * l) with hBx
  have e : ∫ t, k t * g (z + h - t) = ∫ w, k (w + h) * g (z - w) := by
    rw [← integral_add_right_eq_self (fun t => k t * g (z + h - t)) h]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only [add_sub_add_right_eq_sub])
  have hm : Measurable fun w : Vec d => ‖g (z - w)‖ₑ :=
    (hg.comp (measurable_const.sub measurable_id)).enorm
  have h1 : ∫⁻ w, ‖k (w + h) * g (z - w)‖ₑ ≤
      ENNReal.ofReal (B * (l ^ d)⁻¹) * ∫⁻ w in Bx, ‖g (z - w)‖ₑ := by
    rw [← lintegral_const_mul _ hm, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun w => ?_
    by_cases hw : k (w + h) = 0
    · simp [hw]
    have hwB : w ∈ Bx := by
      rw [hBx, mem_closedBall_zero_iff]
      have h2 := hsupp _ hw
      have h3 : ‖w‖ ≤ ‖w + h‖ + ‖h‖ := by
        have := norm_sub_le (w + h) h
        rwa [add_sub_cancel_right] at this
      linarith
    rw [Set.indicator_of_mem hwB, enorm_mul]
    refine mul_le_mul_left ?_ _
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hk _)
  have h4 : ∫⁻ w in Bx, ‖g (z - w)‖ₑ = volume Bx * ∫⁻ w, ‖g (z - w)‖ₑ ∂boxMeasure d l := by
    have h0 : volume Bx ≠ 0 := by
      rw [hBx, volume_box hl0, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have ht : volume Bx ≠ (⊤ : ℝ≥0∞) := by rw [hBx, volume_box hl0]; exact ENNReal.ofReal_ne_top
    rw [boxMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 ht, one_mul]
  have hc : ENNReal.ofReal (B * (l ^ d)⁻¹) * volume Bx = ENNReal.ofReal (4 ^ d * B) := by
    rw [hBx, volume_box hl0, ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1
    have : l ^ d ≠ 0 := (pow_pos hl0 d).ne'
    field_simp
  have h5 : ‖∫ t, k t * g (z + h - t)‖ₑ ≤
      ENNReal.ofReal (4 ^ d * B) * ∫⁻ w, ‖g (z - w)‖ₑ ∂boxMeasure d l := by
    rw [e, ← hc, mul_assoc, ← h4]
    exact (enorm_integral_le_lintegral_enorm _).trans h1
  have h6 : ∀ᵐ w ∂boxMeasure d l, ‖g (z - w)‖ₑ ^ 2 ≤ G (z - w) := by
    have h7 := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hgG
    exact Measure.ae_smul_measure (ae_restrict_of_ae h7) _
  refine (pow_le_pow_left' h5 2).trans ?_
  rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg (by positivity) hB)]
  refine mul_le_mul_right ?_ _
  refine (sq_lintegral_le hm.aemeasurable).trans ?_
  rw [measure_univ, one_mul]
  exact lintegral_mono_ae h6

/-! ## The mean at the length `l` -/

/-- The density of the mean at the length `l`, as a real function. -/
noncomputable def kern (χ : Vec d → ℝ) (l : ℝ) (t : Vec d) : ℝ := (l ^ d)⁻¹ * χ (l⁻¹ • t)

theorem kernelMean_eq_kern {χ : Vec d → ℝ} {l : ℝ} (hl : 0 < l) (g : Vec d → ℝ) (x : Vec d) :
    kernelMean χ (l • 1) g x = ∫ y, kern χ l (x - y) * g y := by
  unfold kernelMean kern
  rw [det_smul_one, inv_smul_one hl.ne']
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [smul_mulVec, one_mulVec, smul_eq_mul])

theorem kernelMean_eq_kern' {χ : Vec d → ℝ} {l : ℝ} (hl : 0 < l) (g : Vec d → ℝ) (x : Vec d) :
    kernelMean χ (l • 1) g x = ∫ t, kern χ l t * g (x - t) := by
  rw [kernelMean_eq_kern hl, ← integral_sub_left_eq_self (fun t => kern χ l t * g (x - t)) volume x]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [sub_sub_cancel])

theorem contDiff_kern {χ : Vec d → ℝ} (hχ : IsBump χ) (l : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (kern χ l) :=
  contDiff_const.mul (hχ.contDiff.comp (contDiff_const_smul _))

theorem hasCompactSupport_kern {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) :
    HasCompactSupport (kern χ l) :=
  ((hasCompactSupport_of_bump hχ).comp_smul (inv_ne_zero hl.ne')).mul_left

theorem exists_bump_bounds {χ : Vec d → ℝ} (hχ : IsBump χ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |χ t| ≤ M) ∧ ∀ t, ‖fderiv ℝ χ t‖ ≤ M := by
  obtain ⟨a, ha⟩ := (hasCompactSupport_of_bump hχ).exists_bound_of_continuous
    hχ.contDiff.continuous
  obtain ⟨b, hb⟩ := ((hasCompactSupport_of_bump hχ).fderiv ℝ).exists_bound_of_continuous
    (hχ.contDiff.continuous_fderiv (by simp))
  exact ⟨max (max a b) 0, le_max_right _ _,
    fun t => (ha t).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun t => (hb t).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

theorem norm_le_of_bump_ne {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) {t : Vec d}
    (h : l⁻¹ • t ∈ tsupport χ) : ‖t‖ ≤ l := by
  obtain ⟨w, hw, e⟩ := hχ.support h
  rw [zero_add, one_mulVec] at e
  have h1 := norm_le_one_of_vecNormSq hw.le
  rw [← e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl, inv_mul_le_iff₀ hl, mul_one] at h1
  exact h1

/-- The mean of `g` on the closed cell of `z`. -/
theorem enorm_sq_mean_le {χ : Vec d → ℝ} (hχ : IsBump χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, |χ t| ≤ M) {l : ℝ} (hl : 1 ≤ l) {g : Vec d → ℝ} (hg : Measurable g)
    {G : Vec d → ℝ≥0∞} (hgG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖g y‖ₑ ^ 2 ≤ G y)
    (z : Vec d) {h : Vec d} (hh : ‖h‖ ≤ 1 / 2) :
    ‖kernelMean χ (l • 1) g (z + h)‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 ^ d * M) ^ 2) * boxAvg l G z := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  rw [kernelMean_eq_kern' hl0]
  refine enorm_sq_integral_kernel_le hl hM0 (fun t => ?_) (fun t ht => ?_) hg hgG z hh
  · have h0 : 0 ≤ (l ^ d)⁻¹ := by positivity
    rw [kern, abs_mul, abs_of_nonneg h0, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) h0
  · refine norm_le_of_bump_ne hχ hl0 (subset_tsupport _ fun h0 => ht ?_)
    rw [kern, h0, mul_zero]

theorem hasFDerivAt_kernelMean {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l)
    {g : Vec d → ℝ} (hg : LocallyIntegrable g) (x : Vec d) :
    DifferentiableAt ℝ (kernelMean χ (l • 1) g) x ∧ ∀ v,
      fderiv ℝ (kernelMean χ (l • 1) g) x v = ∫ t, fderiv ℝ (kern χ l) t v * g (x - t) := by
  have hc := hasCompactSupport_kern hχ hl
  have hs : ContDiff ℝ 1 (kern χ l) := (contDiff_kern hχ l).of_le (by exact_mod_cast le_top)
  have e : kernelMean χ (l • 1) g = kern χ l ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := by
    funext y
    rw [kernelMean_eq_kern' hl, convolution_def]
    rfl
  have h := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hs hg x
  rw [e]
  refine ⟨h.differentiableAt, fun v => ?_⟩
  have hex := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.mul ℝ ℝ).precompL (Vec d)) (hs.continuous_fderiv one_ne_zero) hg x
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

theorem fderiv_kern {χ : Vec d → ℝ} (hχ : IsBump χ) (l : ℝ) (t v : Vec d) :
    fderiv ℝ (kern χ l) t v = (l ^ d)⁻¹ * fderiv ℝ χ (l⁻¹ • t) (l⁻¹ • v) := by
  have hχd : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have h : HasFDerivAt (kern χ l) ((l ^ d)⁻¹ •
      (fderiv ℝ χ (l⁻¹ • t)).comp (l⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) t :=
    ((hχd (l⁻¹ • t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_smul l⁻¹)).const_mul _
  rw [h.fderiv]
  simp

/-- The derivatives of the mean of `g` on the closed cell of `z`. -/
theorem enorm_sq_fderiv_mean_le {χ : Vec d → ℝ} (hχ : IsBump χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖fderiv ℝ χ t‖ ≤ M) {l : ℝ} (hl : 1 ≤ l) {g : Vec d → ℝ} (hg : Measurable g)
    (hgi : LocallyIntegrable g) {G : Vec d → ℝ≥0∞}
    (hgG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖g y‖ₑ ^ 2 ≤ G y)
    (z : Vec d) {h : Vec d} (hh : ‖h‖ ≤ 1 / 2) (i : Fin d) :
    ‖fderiv ℝ (kernelMean χ (l • 1) g) (z + h) (Pi.single i 1)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 ^ d * M) ^ 2 / l ^ 2) * boxAvg l G z := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  rw [(hasFDerivAt_kernelMean hχ hl0 hgi _).2]
  have e : (4 ^ d * M) ^ 2 / l ^ 2 = (4 ^ d * (M / l)) ^ 2 := by ring
  rw [e]
  refine enorm_sq_integral_kernel_le hl (by positivity) (fun t => ?_) (fun t ht => ?_) hg hgG z hh
  · have h0 : 0 ≤ (l ^ d)⁻¹ := by positivity
    rw [fderiv_kern hχ, abs_mul, abs_of_nonneg h0, mul_comm (M / l)]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ χ (l⁻¹ • t)).le_of_opNorm_le (hM _) _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl0, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ?_) hM0
    exact norm_single_one_le i
  · refine norm_le_of_bump_ne hχ hl0 (tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 => ht ?_))
    rw [fderiv_kern hχ, h0]
    simp

/-! ## Components -/

theorem integrable_kern_mul {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l)
    {g : Vec d → ℝ} (hg : LocallyIntegrable g) (x : Vec d) :
    Integrable fun y => kern χ l (x - y) * g y := by
  have h1 : Continuous fun y => kern χ l (x - y) :=
    (contDiff_kern hχ l).continuous.comp (continuous_const.sub continuous_id)
  have h2 : HasCompactSupport fun y => kern χ l (x - y) :=
    (hasCompactSupport_kern hχ hl).comp_homeomorph (Homeomorph.subLeft x)
  exact hg.integrable_smul_left_of_hasCompactSupport h1 h2

theorem kernelMean_apply {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l)
    {g : Vec d → Vec d} (hg : ∀ i, LocallyIntegrable fun y => g y i) (x : Vec d) (i : Fin d) :
    kernelMean χ (l • 1) g x i = kernelMean χ (l • 1) (fun y => g y i) x := by
  have e : kernelMean χ (l • 1) g x = ∫ y, kern χ l (x - y) • g y := by
    unfold kernelMean kern
    rw [det_smul_one, inv_smul_one hl.ne']
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [smul_mulVec, one_mulVec])
  have hint : Integrable fun y => kern χ l (x - y) • g y :=
    Integrable.of_eval fun j => integrable_kern_mul hχ hl (hg j) x
  rw [e, kernelMean_eq_kern hl]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm
    hint).symm

/-- The partial derivatives of a locally Lipschitz function are locally integrable. -/
theorem locallyIntegrable_partial {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) (i : Fin d) :
    LocallyIntegrable fun y => fderiv ℝ Φ y (Pi.single i 1) := by
  intro x
  obtain ⟨L, U, hU, hL⟩ := hΦ x
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, ?_⟩
  refine IntegrableOn.of_bound measure_ball_lt_top
    (measurable_fderiv_apply_const ℝ Φ _).aestronglyMeasurable (L : ℝ) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have h1 : ‖fderiv ℝ Φ y‖ ≤ L := norm_fderiv_le_of_lipschitzOn ℝ
    (Metric.isOpen_ball.mem_nhds hy) (hL.mono hεU)
  refine ((fderiv ℝ Φ y).le_of_opNorm_le h1 _).trans (mul_le_of_le_one_right L.coe_nonneg ?_)
  exact norm_single_one_le i

end HDHC.K9
