module

public import HDHC.Defs.Compact.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Means with one bump: the facts used by `MeanPotential.Stmt`

The mean `kernelMean χ L` is the convolution with the rescaled bump. Here: it is smooth, two means
commute, and for a locally Lipschitz function the gradient of the mean is the mean of the gradient.
-/

public section

open MeasureTheory Matrix Metric
open scoped ENNReal NNReal ContDiff Convolution

namespace HDHC

namespace MeanPotential

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## The rescaled bump -/

/-- The kernel of `P_L`: `(det L)⁻¹ χ(L⁻¹ z)`. -/
@[expose] noncomputable def meanKernel (χ : Vec d → ℝ) (L : Mat d) (z : Vec d) : ℝ :=
  L.det⁻¹ * χ (L⁻¹ *ᵥ z)

theorem hasCompactSupport_bump {χ : Vec d → ℝ} (hχ : IsBump χ) : HasCompactSupport χ := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Vec d) 1) (isClosed_tsupport _)
    (hχ.support.trans ?_)
  rintro x ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff, zero_add, one_mulVec, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : w i * w i ≤ vecNormSq w :=
    Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

theorem contDiff_meanKernel {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : Mat d) :
    ContDiff ℝ ∞ (meanKernel χ L) :=
  contDiff_const.mul (hχ.comp (Matrix.mulVecLin L⁻¹).toContinuousLinearMap.contDiff)

theorem hasCompactSupport_meanKernel {χ : Vec d → ℝ} (hχ : HasCompactSupport χ) {L : Mat d}
    (hL : L.PosDef) : HasCompactSupport (meanKernel χ L) := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hL.det_pos.ne'
  have hK : IsCompact ((fun w => L *ᵥ w) '' tsupport χ) :=
    hχ.isCompact.image (Matrix.mulVecLin L).continuous_of_finiteDimensional
  refine HasCompactSupport.intro hK fun z hz => ?_
  have h0 : χ (L⁻¹ *ᵥ z) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem => hz ⟨L⁻¹ *ᵥ z, hmem, ?_⟩
    simp only [mulVec_mulVec, mul_nonsing_inv L hu, one_mulVec]
  simp [meanKernel, h0]

theorem meanKernel_nonneg {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) (z : Vec d) :
    0 ≤ meanKernel χ L z :=
  mul_nonneg (inv_nonneg.2 hL.det_pos.le) (hχ.nonneg _)

theorem integral_meanKernel {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) :
    ∫ z, meanKernel χ L z = 1 := by
  have hdet : L.det ≠ 0 := hL.det_pos.ne'
  have hdet' : (L⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet'
  have hχm : AEStronglyMeasurable χ (Measure.map (Matrix.toLin' L⁻¹) volume) :=
    hχ.contDiff.continuous.aestronglyMeasurable
  have h := integral_map (μ := volume)
    (Matrix.toLin' L⁻¹).continuous_of_finiteDimensional.aemeasurable hχm
  rw [hmap, integral_smul_measure, hχ.integral, det_nonsing_inv, Ring.inverse_eq_inv', inv_inv,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos hL.det_pos] at h
  simp only [meanKernel, integral_const_mul]
  simp only [toLin'_apply, smul_eq_mul, mul_one] at h
  rw [← h, inv_mul_cancel₀ hdet]

/-! ## The mean as a convolution -/

theorem kernelMean_eq_integral (χ : Vec d → ℝ) (L : Mat d) (g : Vec d → V) (x : Vec d) :
    kernelMean χ L g x = ∫ t, meanKernel χ L t • g (x - t) := by
  rw [kernelMean, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [meanKernel, sub_sub_cancel]

theorem kernelMean_eq_convolution (χ : Vec d → ℝ) (L : Mat d) (g : Vec d → V) :
    kernelMean χ L g = meanKernel χ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [kernelMean_eq_integral, convolution_def]
  rfl

theorem integrable_meanKernel_smul {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {g : Vec d → V} (hg : LocallyIntegrable g) (x : Vec d) :
    Integrable fun t => meanKernel χ L t • g (x - t) :=
  (hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_meanKernel hχ.contDiff L).continuous hg x

theorem contDiff_kernelMean {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {g : Vec d → V} (hg : LocallyIntegrable g) : ContDiff ℝ ∞ (kernelMean χ L g) := by
  rw [kernelMean_eq_convolution]
  exact (hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL).contDiff_convolution_left
    _ (contDiff_meanKernel hχ.contDiff L) hg

/-- A continuous linear map passes through a mean. -/
theorem clm_kernelMean [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (T : V →L[ℝ] W) {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {g : Vec d → V} (hg : LocallyIntegrable g) (x : Vec d) :
    T (kernelMean χ L g x) = kernelMean χ L (fun y => T (g y)) x := by
  rw [kernelMean_eq_integral, kernelMean_eq_integral,
    ← T.integral_comp_comm (integrable_meanKernel_smul hχ hL hg x)]
  simp only [map_smul]

theorem kernelMean_apply {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) {m : ℕ}
    {g : Vec d → Vec m} (hg : LocallyIntegrable g) (x : Vec d) (i : Fin m) :
    kernelMean χ L g x i = kernelMean χ L (fun y => g y i) x :=
  clm_kernelMean (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) hχ hL hg x

theorem kernelMean_sub {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {f g : Vec d → V} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (x : Vec d) :
    kernelMean χ L (fun y => f y - g y) x = kernelMean χ L f x - kernelMean χ L g x := by
  simp only [kernelMean_eq_integral, smul_sub]
  exact integral_sub (integrable_meanKernel_smul hχ hL hf x) (integrable_meanKernel_smul hχ hL hg x)

/-! ## Two means commute -/

private theorem integrable_double {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) {g : Vec d → V} (hg : LocallyIntegrable g) (x : Vec d) :
    Integrable (fun p : Vec d × Vec d =>
      meanKernel χ L' p.1 • meanKernel χ L p.2 • g (x - p.1 - p.2)) (volume.prod volume) := by
  have hc := contDiff_meanKernel hχ.contDiff L
  have hc' := (contDiff_meanKernel hχ.contDiff L').continuous
  have hs := hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL
  have hs' := hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL'
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨R', hR'⟩ := hs'.isCompact.isBounded.subset_closedBall (0 : Vec d)
  set B : Set (Vec d) := closedBall x (R + R') with hB
  have hgB : Integrable (B.indicator g) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hg.integrableOn_isCompact (isCompact_closedBall _ _))
  have h1 : Integrable (fun q : Vec d × Vec d =>
      meanKernel χ L q.2 • B.indicator g (q.1 - q.2)) (volume.prod volume) :=
    (hc.continuous.integrable_of_hasCompactSupport hs).convolution_integrand
      (ContinuousLinearMap.lsmul ℝ ℝ) hgB
  have h2 : Integrable (fun p : Vec d × Vec d =>
      meanKernel χ L p.2 • B.indicator g (x - p.1 - p.2)) (volume.prod volume) :=
    (((Measure.measurePreserving_sub_left volume x).prod
      (MeasurePreserving.id volume)).integrable_comp h1.aestronglyMeasurable).2 h1
  obtain ⟨C, hC⟩ := hs'.exists_bound_of_continuous hc'
  have h3 := h2.bdd_smul (φ := fun p : Vec d × Vec d => meanKernel χ L' p.1) C
    (hc'.comp continuous_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun p => hC p.1)
  refine h3.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.smul_apply']
  by_cases h' : meanKernel χ L' p.1 = 0
  · simp [h']
  by_cases h : meanKernel χ L p.2 = 0
  · simp [h]
  have m1 : ‖p.1‖ ≤ R' := by simpa using hR' (subset_tsupport _ h')
  have m2 : ‖p.2‖ ≤ R := by simpa using hR (subset_tsupport _ h)
  have hmem : x - p.1 - p.2 ∈ B := by
    rw [hB, mem_closedBall, dist_eq_norm,
      show x - p.1 - p.2 - x = -(p.1 + p.2) by abel, norm_neg]
    exact (norm_add_le _ _).trans (by linarith)
  rw [Set.indicator_of_mem hmem]

theorem kernelMean_comm [CompleteSpace V] {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d}
    (hL : L.PosDef) (hL' : L'.PosDef) {g : Vec d → V} (hg : LocallyIntegrable g) (x : Vec d) :
    kernelMean χ L' (kernelMean χ L g) x = kernelMean χ L (kernelMean χ L' g) x := by
  have key : ∀ M M' : Mat d, M.PosDef → M'.PosDef → kernelMean χ M' (kernelMean χ M g) x =
      ∫ p : Vec d × Vec d, meanKernel χ M' p.1 • meanKernel χ M p.2 • g (x - p.1 - p.2)
        ∂(volume.prod volume) := by
    intro M M' hM hM'
    rw [integral_prod _ (integrable_double hχ hM hM' hg x), kernelMean_eq_integral]
    simp only [kernelMean_eq_integral, integral_smul]
  rw [key L L' hL hL', key L' L hL' hL, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [smul_comm, sub_right_comm]

/-! ## Locally Lipschitz functions -/

theorem ae_differentiableAt_of_locallyLipschitz {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) :
    ∀ᵐ x : Vec d, DifferentiableAt ℝ Φ x := by
  have h : ∀ n : ℕ, ∀ᵐ x : Vec d, x ∈ ball (0 : Vec d) n → DifferentiableAt ℝ Φ x := by
    intro n
    obtain ⟨K, hK⟩ := (hΦ.locallyLipschitzOn (s := closedBall (0 : Vec d) n)
      ).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    obtain ⟨g, hg, hgΦ⟩ := hK.extend_real
    filter_upwards [hg.ae_differentiableAt_of_real] with x hx hmem
    exact hx.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmem)
      fun y hy => hgΦ (ball_subset_closedBall hy))
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa using hn)

theorem measurable_vecGrad (Φ : Vec d → ℝ) : Measurable (vecGrad Φ) :=
  Measurable.of_eval fun _ => measurable_fderiv_apply_const ℝ Φ _

theorem locallyIntegrable_vecGrad {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) :
    LocallyIntegrable (vecGrad Φ) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨C, hC⟩ := (hΦ.locallyLipschitzOn (s := closedBall (0 : Vec d) (R + 1))
    ).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine IntegrableOn.of_bound hK.measure_lt_top
    (measurable_vecGrad Φ).aestronglyMeasurable
    (C * ∑ i : Fin d, ‖(Pi.single i 1 : Vec d)‖) ?_
  refine (ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx' : closedBall (0 : Vec d) (R + 1) ∈ nhds x := by
    refine Filter.mem_of_superset (ball_mem_nhds x one_pos) fun y hy => ?_
    have h1 : dist x 0 ≤ R := hR hx
    exact mem_closedBall.2 ((dist_triangle y x 0).trans (by linarith [mem_ball.1 hy]))
  have hf := norm_fderiv_le_of_lipschitzOn ℝ hx' hC
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine ((fderiv ℝ Φ x).le_of_opNorm_le hf _).trans ?_
  gcongr
  exact Finset.single_le_sum (f := fun j : Fin d => ‖(Pi.single j 1 : Vec d)‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem hasFDerivAt_kernelMean {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) (x : Vec d) :
    Integrable (fun t => meanKernel χ L t • fderiv ℝ Φ (x - t)) ∧
      HasFDerivAt (kernelMean χ L Φ) (∫ t, meanKernel χ L t • fderiv ℝ Φ (x - t)) x := by
  have hc := (contDiff_meanKernel hχ.contDiff L).continuous
  have hs := hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨C, hC⟩ := (hΦ.locallyLipschitzOn (s := closedBall x (R + 1))
    ).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have hfun : kernelMean χ L Φ = fun y => ∫ t, meanKernel χ L t • Φ (y - t) :=
    funext fun y => kernelMean_eq_integral χ L Φ y
  rw [hfun]
  refine hasFDerivAt_integral_of_dominated_loc_of_lip
    (F := fun y t => meanKernel χ L t • Φ (y - t))
    (F' := fun t => meanKernel χ L t • fderiv ℝ Φ (x - t))
    (bound := fun t => ‖meanKernel χ L t‖ * C) (ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y =>
      (hc.smul (hΦ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact integrable_meanKernel_smul hχ hL hΦ.continuous.locallyIntegrable x
  · exact hc.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ Φ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : meanKernel χ L t = 0
    · simp only [ht, zero_smul]
      exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken zero_le
    have htR : ‖t‖ ≤ R := by simpa using hR (subset_tsupport _ ht)
    have hmaps : ∀ y ∈ ball x 1, y - t ∈ closedBall x (R + 1) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm, show y - t - x = (y - x) - t by abel]
      refine (norm_sub_le _ _).trans ?_
      have := mem_ball.1 hy
      rw [dist_eq_norm] at this
      linarith
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [dist_smul₀, Real.coe_nnabs, abs_mul, abs_norm, NNReal.abs_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (hC.dist_le_mul _ (hmaps y hy) _ (hmaps z hz)).trans_eq ?_
    rw [dist_sub_right]
  · exact (hc.integrable_of_hasCompactSupport hs).norm.mul_const _
  · have hd := ae_differentiableAt_of_locallyLipschitz hΦ
    have hmp : MeasurePreserving (fun t : Vec d => x - t) volume volume :=
      Measure.measurePreserving_sub_left volume x
    filter_upwards [hmp.quasiMeasurePreserving.ae hd] with t ht
    have h1 : HasFDerivAt (fun y => Φ (y - t)) (fderiv ℝ Φ (x - t)) x := by
      have := ht.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id] using this
    exact h1.const_smul (meanKernel χ L t)

/-- `∇ P_L Φ = P_L ∇Φ`. -/
theorem vecGrad_kernelMean {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) :
    vecGrad (kernelMean χ L Φ) = kernelMean χ L (vecGrad Φ) := by
  funext x i
  obtain ⟨hint, hd⟩ := hasFDerivAt_kernelMean hχ hL hΦ x
  rw [kernelMean_apply hχ hL (locallyIntegrable_vecGrad hΦ), kernelMean_eq_integral]
  change fderiv ℝ (kernelMean χ L Φ) x (Pi.single i 1) = _
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hint]
  rfl

end MeanPotential

end HDHC
