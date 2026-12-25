module

public import HDHC.Proofs.Compact.MeanPotential.Means
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals along segments and the skew potential

The integrals `∫ w(y) ∫_0^1 f(x - s y) ds dy`, the potential `σ` of (7.11), its divergence and the
two bounds.
-/

public section

open MeasureTheory Matrix Metric
open scoped ENNReal NNReal ContDiff

namespace HDHC

namespace MeanPotential

variable {d : ℕ}

/-! ## Weighted integrals over segments -/

/-- `ds dy` on `[0, 1] × ℝ^d`. -/
@[expose] noncomputable def segMeasure (d : ℕ) : Measure (ℝ × Vec d) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume

/-- `∫ w(y) ∫_0^1 f(x - s y) ds dy`. -/
@[expose] noncomputable def segInt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : Vec d → ℝ) (f : Vec d → V) (x : Vec d) : V :=
  ∫ p, w p.2 • f (x - p.1 • p.2) ∂segMeasure d

theorem integrable_seg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : Vec d → ℝ}
    (hw : Continuous w) (hws : HasCompactSupport w) {f : Vec d → V} (hf : Continuous f)
    (x : Vec d) : Integrable (fun p => w p.2 • f (x - p.1 • p.2)) (segMeasure d) := by
  have hc : Continuous fun p : ℝ × Vec d => w p.2 • f (x - p.1 • p.2) :=
    (hw.comp continuous_snd).smul
      (hf.comp (continuous_const.sub (continuous_fst.smul continuous_snd)))
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ tsupport w) := isCompact_Icc.prod hws.isCompact
  have h1 : IntegrableOn (fun p : ℝ × Vec d => w p.2 • f (x - p.1 • p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod volume) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) 1 ×ˢ tsupport w)
      (hc.continuousOn.integrableOn_compact hK)
      (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
    have : p.2 ∉ tsupport w := fun h => hp.2 ⟨hp.1.1, h⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1

theorem hasFDerivAt_segInt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w) {f : Vec d → V}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    HasFDerivAt (segInt w f) (segInt w (fderiv ℝ f) x) x := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨R, hR⟩ := hws.isCompact.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) (‖x‖ + 1 + |R|)
    ).exists_bound_of_continuousOn hfd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y (p : ℝ × Vec d) => w p.2 • f (y - p.1 • p.2))
    (F' := fun y (p : ℝ × Vec d) => w p.2 • fderiv ℝ f (y - p.1 • p.2))
    (bound := fun p : ℝ × Vec d => ‖w p.2‖ * C) (ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun y => (integrable_seg hw hws hf.continuous y).1)
    (integrable_seg hw hws hf.continuous x) (integrable_seg hw hws hfd x).1 ?_ ?_ ?_
  · have h01 : ∀ᵐ p ∂segMeasure d, p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [segMeasure]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h01] with p hp y hy
    rw [norm_smul]
    by_cases h0 : w p.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    have h1 : ‖p.2‖ ≤ R := by simpa using hR (subset_tsupport _ h0)
    have h2 : ‖y‖ ≤ ‖x‖ + 1 := by
      have := norm_le_insert' y x
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have h3 : ‖p.1 • p.2‖ ≤ |R| := by
      rw [norm_smul, Real.norm_of_nonneg hp.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (h1.trans (le_abs_self _))
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by linarith)
  · have h := (integrable_seg (f := fun _ => (1 : ℝ)) hw.norm hws.norm continuous_const x)
    simp only [smul_eq_mul, mul_one] at h
    exact h.mul_const C
  · refine Filter.Eventually.of_forall fun p y _ => ?_
    have h1 : HasFDerivAt (fun y => f (y - p.1 • p.2)) (fderiv ℝ f (y - p.1 • p.2)) y := by
      have := (hf.differentiable (by simp) (y - p.1 • p.2)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (p.1 • p.2))
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id] using this
    exact h1.const_smul (w p.2)

private theorem contDiff_segInt_nat {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    (k : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : Vec d → V), ContDiff ℝ ∞ f → ContDiff ℝ k (segInt w f) := by
  induction k with
  | zero =>
    intro V _ _ _ f hf
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => ?_)
    exact (hasFDerivAt_segInt hw hws hf x).continuousAt
  | succ k ih =>
    intro V _ _ _ f hf
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_segInt hw hws hf x).differentiableAt, by simp, ?_⟩
    have : fderiv ℝ (segInt w f) = segInt w (fderiv ℝ f) :=
      funext fun x => (hasFDerivAt_segInt hw hws hf x).fderiv
    rw [this]
    exact ih _ _ (hf.fderiv_right (by simp))

theorem contDiff_segInt {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (segInt w f) :=
  contDiff_infty.2 fun k => contDiff_segInt_nat hw hws k ℝ f hf

theorem segInt_eq_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w) {f : Vec d → V}
    (hf : Continuous f) (x : Vec d) :
    segInt w f x = ∫ y, w y • ∫ s in (0 : ℝ)..1, f (x - s • y) := by
  have h := integrable_seg hw hws hf x
  rw [segInt, segMeasure] at *
  rw [integral_prod_symm _ h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [integral_smul, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

theorem integrable_smul_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w) {f : Vec d → V}
    (hf : Continuous f) (x : Vec d) :
    Integrable fun y => w y • ∫ s in (0 : ℝ)..1, f (x - s • y) := by
  have h := integrable_seg hw hws hf x
  rw [segMeasure] at h
  refine h.integral_prod_right.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [integral_smul, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-! ## The fundamental theorem on segments -/

theorem integral_fderiv_segment {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (x y : Vec d) :
    ∫ s in (0 : ℝ)..1, fderiv ℝ f (x - s • y) y = f x - f (x - y) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -f (x - s • y)) (fderiv ℝ f (x - s • y) y) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x - s • y) (-y) s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_sub x
    have h2 := ((hf.differentiable (by simp) (x - s • y)).hasFDerivAt.comp_hasDerivAt s h1).neg
    exact h2.congr_deriv (by rw [map_neg, neg_neg])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)]
  · simp only [one_smul, zero_smul, sub_zero]
    ring
  · exact Continuous.intervalIntegrable (((hf.continuous_fderiv (by simp)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
      continuous_const) _ _

theorem fderiv_apply_eq_vecDot (f : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ f x v = vecDot v (vecGrad f x) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul, vecDot, vecGrad]

/-- For a locally Lipschitz `Ψ` and almost every `y`, the increment of `Ψ` over the segment from
`x - y` to `x` is at most the integral of `|y · ∇Ψ|`. -/
theorem ae_enorm_sub_le_segment {Ψ : Vec d → ℝ} (hΨ : LocallyLipschitz Ψ) (x : Vec d) :
    ∀ᵐ y : Vec d, ‖Ψ x - Ψ (x - y)‖ₑ ≤
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖vecDot y (vecGrad Ψ (x - s • y))‖ₑ := by
  have hd := ae_differentiableAt_of_locallyLipschitz hΨ
  have hm : MeasurableSet {p : ℝ × Vec d | DifferentiableAt ℝ Ψ (x - p.1 • p.2)} :=
    (measurableSet_of_differentiableAt ℝ Ψ).preimage
      (measurable_const.sub (measurable_fst.smul measurable_snd))
  have h1 : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ᵐ y : Vec d,
      DifferentiableAt ℝ Ψ (x - s • y) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hq : Measure.QuasiMeasurePreserving (fun y : Vec d => x - s • y) volume volume := by
      have h2 : Measure.QuasiMeasurePreserving (fun y : Vec d => s • y) volume volume := by
        refine ⟨measurable_const_smul s, ?_⟩
        rw [Measure.map_addHaar_smul volume hs.1.ne']
        exact Measure.smul_absolutelyContinuous
      exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.comp h2
    exact hq.ae hd
  have h3 := (Measure.ae_ae_comm (p := fun s y => DifferentiableAt ℝ Ψ (x - s • y)) hm).1 h1
  filter_upwards [h3] with y hy
  set g : ℝ → ℝ := fun s => Ψ (x - s • y) with hg
  have hcurve : Continuous fun s : ℝ => x - s • y :=
    continuous_const.sub (continuous_id.smul continuous_const)
  obtain ⟨C, hC⟩ := (hΨ.locallyLipschitzOn (s := (fun s : ℝ => x - s • y) '' Set.uIcc 0 1)
    ).exists_lipschitzOnWith_of_compact (isCompact_uIcc.image hcurve)
  have hlc : LipschitzWith ‖y‖₊ fun s : ℝ => x - s • y := by
    refine LipschitzWith.of_dist_le_mul fun a b => le_of_eq ?_
    rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, mul_comm, dist_eq_norm]
  have hgl : LipschitzOnWith (C * ‖y‖₊) g (Set.uIcc 0 1) :=
    hC.comp hlc.lipschitzOnWith (Set.mapsTo_image _ _)
  have hac := hgl.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hder : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      deriv g s = -vecDot y (vecGrad Ψ (x - s • y)) := by
    filter_upwards [hy] with s hs
    have h1' : HasDerivAt (fun s : ℝ => x - s • y) (-y) s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_sub x
    have h2 := hs.hasFDerivAt.comp_hasDerivAt s h1'
    rw [hg]
    refine h2.deriv.trans ?_
    rw [map_neg, fderiv_apply_eq_vecDot]
  have e : Ψ x - Ψ (x - y) = -∫ s in Set.Ioc (0 : ℝ) 1, deriv g s := by
    rw [← intervalIntegral.integral_of_le zero_le_one, hftc]
    simp [hg]
  rw [e, enorm_neg, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [hder] with s hs
  rw [hs, enorm_neg]

/-- The bound for the difference `Ψ - P_L Ψ`. -/
theorem enorm_sub_kernelMean_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {Ψ : Vec d → ℝ} (hΨ : LocallyLipschitz Ψ) (x : Vec d) :
    ‖Ψ x - kernelMean χ L Ψ x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (meanKernel χ L y) *
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖vecDot y (vecGrad Ψ (x - s • y))‖ₑ := by
  have hi : Integrable fun y => meanKernel χ L y := by
    refine (contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport ?_
    exact hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL
  have e : Ψ x - kernelMean χ L Ψ x = ∫ y, meanKernel χ L y * (Ψ x - Ψ (x - y)) := by
    have h2 := integrable_meanKernel_smul hχ hL hΨ.continuous.locallyIntegrable x
    simp only [smul_eq_mul] at h2
    simp only [mul_sub]
    rw [integral_sub (hi.mul_const _) h2, integral_mul_const, integral_meanKernel hχ hL, one_mul,
      kernelMean_eq_integral]
    rfl
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_enorm_sub_le_segment hΨ x] with y hy
  rw [enorm_mul, Real.enorm_of_nonneg (meanKernel_nonneg hχ hL y)]
  exact mul_le_mul' le_rfl hy

/-! ## The skew potential -/

/-- The weight `ρ'(y) y_j`. -/
@[expose] noncomputable def momentKernel (χ : Vec d → ℝ) (L : Mat d) (j : Fin d) (y : Vec d) : ℝ :=
  meanKernel χ L y * y j

theorem continuous_momentKernel {χ : Vec d → ℝ} (hχ : IsBump χ) (L : Mat d) (j : Fin d) :
    Continuous (momentKernel χ L j) :=
  (contDiff_meanKernel hχ.contDiff L).continuous.mul (continuous_apply j)

theorem hasCompactSupport_momentKernel {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    (j : Fin d) : HasCompactSupport (momentKernel χ L j) :=
  (hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL).mul_right

theorem skewPotential_apply {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {D : Vec d → Vec d} (hD : Continuous D) (x : Vec d) (i j : Fin d) :
    skewPotential χ L D x i j =
      segInt (momentKernel χ L j) (fun z => D z i) x -
        segInt (momentKernel χ L i) (fun z => D z j) x := by
  have hc : ∀ k, Continuous fun z => D z k := fun k => (continuous_apply k).comp hD
  have h1 : ∀ k l : Fin d, Integrable fun y =>
      momentKernel χ L l y • ∫ s in (0 : ℝ)..1, D (x - s • y) k := fun k l =>
    integrable_smul_segment (continuous_momentKernel hχ L l)
      (hasCompactSupport_momentKernel hχ hL l) (hc k) x
  have hs : ∀ (k : Fin d) (y : Vec d),
      IntervalIntegrable (fun s : ℝ => D (x - s • y) k) volume 0 1 := fun k y =>
    ((hc k).comp (continuous_const.sub
      (continuous_id.smul continuous_const))).intervalIntegrable _ _
  rw [segInt_eq_integral (continuous_momentKernel hχ L j) (hasCompactSupport_momentKernel hχ hL j)
      (hc i), segInt_eq_integral (continuous_momentKernel hχ L i)
      (hasCompactSupport_momentKernel hχ hL i) (hc j), ← integral_sub (h1 i j) (h1 j i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [momentKernel, meanKernel, smul_eq_mul]
  rw [intervalIntegral.integral_sub ((hs i y).const_mul _) ((hs j y).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem isSkewMat_skewPotential (χ : Vec d → ℝ) (L : Mat d) (D : Vec d → Vec d) (x : Vec d) :
    IsSkewMat (skewPotential χ L D x) := by
  ext i j
  simp only [skewPotential, transpose_apply, Matrix.neg_apply, of_apply]
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  simp only [neg_sub]

theorem contDiff_skewPotential {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D) (i j : Fin d) :
    ContDiff ℝ ∞ fun x => skewPotential χ L D x i j := by
  simp only [skewPotential_apply hχ hL hD.continuous]
  exact (contDiff_segInt (continuous_momentKernel hχ L j) (hasCompactSupport_momentKernel hχ hL j)
    (contDiff_pi.1 hD i)).sub (contDiff_segInt (continuous_momentKernel hχ L i)
      (hasCompactSupport_momentKernel hχ hL i) (contDiff_pi.1 hD j))

/-- `Σ_j ∂_j σ_ij = D_i - P' D_i` for a smooth divergence free `D`. -/
theorem divergence_skewPotential {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D) (hdiv : ∀ x, divergence D x = 0) (x : Vec d)
    (i : Fin d) :
    divergence (fun y => skewPotential χ L D y i) x = D x i - kernelMean χ L D x i := by
  have hc : ∀ k, ContDiff ℝ ∞ fun z => D z k := fun k => contDiff_pi.1 hD k
  have hfd : ∀ k, Continuous (fderiv ℝ fun z => D z k) :=
    fun k => (hc k).continuous_fderiv (by simp)
  have hw := continuous_momentKernel hχ L
  have hws := hasCompactSupport_momentKernel hχ hL
  have hint : ∀ k l : Fin d, Integrable (fun p : ℝ × Vec d =>
      momentKernel χ L l p.2 • fderiv ℝ (fun z => D z k) (x - p.1 • p.2)) (segMeasure d) :=
    fun k l => integrable_seg (hw l) (hws l) (hfd k) x
  have hint' : ∀ (k l : Fin d) (v : Vec d), Integrable (fun p : ℝ × Vec d =>
      momentKernel χ L l p.2 * fderiv ℝ (fun z => D z k) (x - p.1 • p.2) v) (segMeasure d) :=
    fun k l v => (hint k l).apply_continuousLinearMap v
  have hrow : ∀ j, (fderiv ℝ (fun y => skewPotential χ L D y i) x) (Pi.single j 1) j =
      (∫ p, momentKernel χ L j p.2 *
          fderiv ℝ (fun z => D z i) (x - p.1 • p.2) (Pi.single j 1) ∂segMeasure d) -
      ∫ p, momentKernel χ L i p.2 *
          fderiv ℝ (fun z => D z j) (x - p.1 • p.2) (Pi.single j 1) ∂segMeasure d := by
    intro j
    have hσ : ∀ k, DifferentiableAt ℝ (fun y => skewPotential χ L D y i k) x := fun k =>
      (contDiff_skewPotential hχ hL hD i k).differentiable (by simp) x
    rw [fderiv_pi hσ, ContinuousLinearMap.pi_apply]
    simp only [skewPotential_apply hχ hL hD.continuous]
    have h1 := hasFDerivAt_segInt (hw j) (hws j) (hc i) x
    have h2 := hasFDerivAt_segInt (hw i) (hws i) (hc j) x
    rw [show fderiv ℝ (fun y => segInt (momentKernel χ L j) (fun z => D z i) y -
        segInt (momentKernel χ L i) (fun z => D z j) y) x = _ from (h1.sub h2).fderiv,
      _root_.sub_apply, segInt, segInt, ContinuousLinearMap.integral_apply (hint i j),
      ContinuousLinearMap.integral_apply (hint j i)]
    rfl
  have hA : ∑ j, (∫ p, momentKernel χ L j p.2 *
        fderiv ℝ (fun z => D z i) (x - p.1 • p.2) (Pi.single j 1) ∂segMeasure d) =
      D x i - kernelMean χ L D x i := by
    rw [← integral_finsetSum _ fun j _ => hint' i j _]
    have e : ∀ p : ℝ × Vec d, ∑ j, momentKernel χ L j p.2 *
          fderiv ℝ (fun z => D z i) (x - p.1 • p.2) (Pi.single j 1) =
        meanKernel χ L p.2 * fderiv ℝ (fun z => D z i) (x - p.1 • p.2) p.2 := by
      intro p
      rw [fderiv_apply_eq_vecDot (fun z => D z i) (x - p.1 • p.2) p.2, vecDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [momentKernel, vecGrad]
      ring
    simp only [e]
    have hk := (contDiff_meanKernel hχ.contDiff L).continuous
    have hks := hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL
    have hI : Integrable (fun p : ℝ × Vec d => meanKernel χ L p.2 *
        fderiv ℝ (fun z => D z i) (x - p.1 • p.2) p.2) (segMeasure d) := by
      refine (integrable_finsetSum Finset.univ fun j _ => hint' i j (Pi.single j 1)).congr
        (Filter.Eventually.of_forall fun p => e p)
    rw [segMeasure] at hI ⊢
    rw [integral_prod_symm _ hI]
    have e2 : ∀ y : Vec d, ∫ s in Set.Icc (0 : ℝ) 1,
          meanKernel χ L y * fderiv ℝ (fun z => D z i) (x - s • y) y =
        meanKernel χ L y * D x i - meanKernel χ L y * D (x - y) i := by
      intro y
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_fderiv_segment (hc i), mul_sub]
    simp only [e2]
    have h2 := integrable_meanKernel_smul hχ hL (hc i).continuous.locallyIntegrable x
    simp only [smul_eq_mul] at h2
    rw [integral_sub ((hk.integrable_of_hasCompactSupport hks).mul_const _) h2,
      integral_mul_const, integral_meanKernel hχ hL, one_mul,
      kernelMean_apply hχ hL hD.continuous.locallyIntegrable, kernelMean_eq_integral]
    rfl
  have hB : ∑ j, (∫ p, momentKernel χ L i p.2 *
        fderiv ℝ (fun z => D z j) (x - p.1 • p.2) (Pi.single j 1) ∂segMeasure d) = 0 := by
    rw [← integral_finsetSum _ fun j _ => hint' j i _]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
    have h0 : ∑ j, fderiv ℝ (fun z => D z j) (x - p.1 • p.2) (Pi.single j 1) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hdiv (x - p.1 • p.2))
      rw [fderiv_apply ((hD.differentiable (by simp)) _)]
      rfl
    simp only [Pi.zero_apply, ← Finset.mul_sum, h0, mul_zero]
  rw [divergence, Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_sub_distrib, hA, hB, sub_zero]

/-! ## The bound for the skew potential -/

/-- `|u · v| ≤ |u| |v|`. -/
theorem abs_vecDot_le (u v : Vec d) : |vecDot u v| ≤ √(vecNormSq u) * √(vecNormSq v) := by
  have h : ∀ w : Vec d, vecNormSq w = ∑ i, w i ^ 2 := fun w => by
    simp only [vecNormSq, vecDot, sq]
  rw [← Real.sqrt_mul (by rw [h]; positivity), h, h]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

private theorem opNorm_le_of_vecDot {M : Mat d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : Vec d, |vecDot u (M *ᵥ v)| ≤ C * √(vecNormSq u) * √(vecNormSq v)) :
    opNorm M ≤ C := by
  have hn : ∀ v : Vec d, √(vecNormSq v) = ‖WithLp.toLp 2 v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [vecNormSq, vecDot, Real.norm_eq_abs, sq, abs_mul_abs_self]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  set v : Vec d := WithLp.ofLp x with hv
  have hx : x = WithLp.toLp 2 v := rfl
  rw [hx, toEuclideanCLM_toLp]
  have h1 := h (M *ᵥ v) v
  have h2 : vecDot (M *ᵥ v) (M *ᵥ v) = ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 := by
    have h0 : 0 ≤ vecNormSq (M *ᵥ v) := by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [← hn, Real.sq_sqrt h0]
    rfl
  rw [h2, abs_of_nonneg (sq_nonneg _), hn, hn] at h1
  rcases (norm_nonneg (WithLp.toLp 2 (M *ᵥ v))).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith

theorem opNorm_conj_skewPotential_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {D : Vec d → Vec d} (hD : Continuous D) {B : Mat d} (hB : Bᵀ = B) (x : Vec d) :
    ENNReal.ofReal (opNorm (B * skewPotential χ L D x * B)) ≤
      2 * ∫⁻ y, ENNReal.ofReal (meanKernel χ L y) * ∫⁻ s in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (√(vecNormSq (B *ᵥ y)) * √(vecNormSq (B *ᵥ D (x - s • y)))) := by
  set F : ℝ × Vec d → ℝ := fun p => meanKernel χ L p.2 *
    (√(vecNormSq (B *ᵥ p.2)) * √(vecNormSq (B *ᵥ D (x - p.1 • p.2)))) with hF
  have hBc : Continuous fun v : Vec d => B *ᵥ v :=
    (Matrix.mulVecLin B).continuous_of_finiteDimensional
  have hnc : Continuous fun v : Vec d => √(vecNormSq (B *ᵥ v)) := by
    refine Real.continuous_sqrt.comp ?_
    simp only [vecNormSq, vecDot]
    fun_prop
  have hFc : Continuous F :=
    ((contDiff_meanKernel hχ.contDiff L).continuous.comp continuous_snd).mul
      ((hnc.comp continuous_snd).mul (hnc.comp (hD.comp
        (continuous_const.sub (continuous_fst.smul continuous_snd)))))
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (meanKernel_nonneg hχ hL _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have e : (∫⁻ y, ENNReal.ofReal (meanKernel χ L y) * ∫⁻ s in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (√(vecNormSq (B *ᵥ y)) * √(vecNormSq (B *ᵥ D (x - s • y))))) =
      ∫⁻ p, ENNReal.ofReal (F p) ∂segMeasure d := by
    rw [segMeasure, lintegral_prod_symm _ (hFc.measurable.ennreal_ofReal.aemeasurable)]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun s => (ENNReal.ofReal_mul (meanKernel_nonneg hχ hL _)).symm
  rw [e]
  rcases eq_or_ne (∫⁻ p, ENNReal.ofReal (F p) ∂segMeasure d) ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top two_ne_zero]
    exact le_top
  have hFi : Integrable F (segMeasure d) :=
    (lintegral_ofReal_ne_top_iff_integrable hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall hF0)).1 htop
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal (opNorm_le_of_vecDot
    (mul_nonneg zero_le_two (integral_nonneg hF0)) fun u v => ?_)
  set a : Vec d := B *ᵥ u with ha
  set b : Vec d := B *ᵥ v with hb
  have hsym : ∀ z w : Vec d, vecDot z (B *ᵥ w) = vecDot (B *ᵥ z) w := by
    intro z w
    change z ⬝ᵥ B *ᵥ w = (B *ᵥ z) ⬝ᵥ w
    rw [dotProduct_mulVec, ← mulVec_transpose, hB]
  have hexp : vecDot u ((B * skewPotential χ L D x * B) *ᵥ v) =
      ∑ i, ∑ j, a i * b j * skewPotential χ L D x i j := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hsym, ← ha, ← hb]
    simp only [vecDot, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hci : ∀ k, Continuous fun z => D z k := fun k => (continuous_apply k).comp hD
  have hint : ∀ k l : Fin d, Integrable (fun p : ℝ × Vec d =>
      momentKernel χ L l p.2 * D (x - p.1 • p.2) k) (segMeasure d) := fun k l =>
    integrable_seg (continuous_momentKernel hχ L l) (hasCompactSupport_momentKernel hχ hL l)
      (hci k) x
  set G : ℝ × Vec d → ℝ := fun p => ∑ i, ∑ j, a i * b j *
    (momentKernel χ L j p.2 * D (x - p.1 • p.2) i -
      momentKernel χ L i p.2 * D (x - p.1 • p.2) j) with hG
  have hsum : ∑ i, ∑ j, a i * b j * skewPotential χ L D x i j = ∫ p, G p ∂segMeasure d := by
    have h2 : ∀ i j : Fin d, Integrable (fun p : ℝ × Vec d => a i * b j *
        (momentKernel χ L j p.2 * D (x - p.1 • p.2) i -
          momentKernel χ L i p.2 * D (x - p.1 • p.2) j)) (segMeasure d) := fun i j =>
      ((hint i j).sub (hint j i)).const_mul _
    rw [hG, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h2 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [skewPotential_apply hχ hL hD, integral_const_mul, integral_sub (hint i j) (hint j i)]
    rfl
  have hGF : ∀ p, ‖G p‖ ≤ (2 * √(vecNormSq u) * √(vecNormSq v)) * F p := by
    intro p
    set w : Vec d := D (x - p.1 • p.2) with hw
    have e1 : G p = meanKernel χ L p.2 *
        (vecDot a w * vecDot b p.2 - vecDot a p.2 * vecDot b w) := by
      simp only [hG, vecDot, momentKernel, ← hw]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h1 : ∀ z w' : Vec d, |vecDot (B *ᵥ z) w'| ≤ √(vecNormSq z) * √(vecNormSq (B *ᵥ w')) := by
      intro z w'
      rw [← hsym]
      exact abs_vecDot_le _ _
    have h2 := mul_le_mul (h1 u w) (h1 v p.2) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h3 := mul_le_mul (h1 u p.2) (h1 v w) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← ha, ← hb, ← abs_mul] at h2 h3
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (meanKernel_nonneg hχ hL _), hF]
    have h4 := (abs_sub _ _).trans (add_le_add h2 h3)
    refine (mul_le_mul_of_nonneg_left h4 (meanKernel_nonneg hχ hL _)).trans_eq ?_
    simp only [← hw]
    ring
  rw [hexp, hsum, ← Real.norm_eq_abs]
  have hle := norm_integral_le_of_norm_le (hFi.const_mul _) (Filter.Eventually.of_forall hGF)
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  ring

end MeanPotential

end HDHC
