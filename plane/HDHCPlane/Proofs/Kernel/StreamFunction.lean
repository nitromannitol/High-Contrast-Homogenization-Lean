import HDHCPlane.Statements.Kernel.StreamFunction
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Homogenization.Sobolev.W1p.GlobalMollifierLp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Stream functions

Target `HDHC.Plane.StreamFunction.Stmt`. A field `g ∈ L²_loc` of the plane with `div g = 0` is `R
∇σ` for some `σ ∈ H¹_loc`.

The field `F = Rᵀ g = (g₁, -g₀)` is curl-free in the weak sense. Its mollifications are smooth
closed one-forms, so they have potentials `uₙ`, normalized to have mean zero on the unit square.
By the Poincaré inequality `uₙ` is a Cauchy sequence in `L²` of every square. The limits agree on
the overlaps and define `σ`, with weak gradient `F`.
-/

open MeasureTheory Filter Homogenization
open scoped ENNReal Convolution Topology

namespace HDHC.Plane

namespace P6

/-- The coordinate functional of the plane. -/
private noncomputable abbrev coord (i : Fin 2) : Vec 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- The mollifier of radius `1 / (n + 1)`. -/
private noncomputable def moll (n : ℕ) : Vec 2 → ℝ :=
  scaledConvexApproxKernel unitConvexApproxKernel (unitConvexApproxScale n * 1)

private theorem radius_pos (n : ℕ) : 0 < unitConvexApproxScale n * 1 := by
  rw [mul_one, unitConvexApproxScale]
  positivity

private theorem contDiff_moll (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (moll n) :=
  contDiff_scaledConvexApproxKernel isConvexApproxKernel_unitConvexApproxKernel _

private theorem hasCompactSupport_moll (n : ℕ) : HasCompactSupport (moll n) :=
  hasCompactSupport_scaledConvexApproxKernel
    isConvexApproxKernel_unitConvexApproxKernel.compactSupport (radius_pos n)

private theorem moll_eq_zero (n : ℕ) {t : Vec 2} (ht : 1 < ‖t‖) : moll n t = 0 := by
  have ha := radius_pos n
  have ha1 : unitConvexApproxScale n * 1 ≤ 1 := by
    rw [mul_one]
    exact unitConvexApproxScale_le_one n
  set a := unitConvexApproxScale n * 1 with had
  have h1 : unitConvexApproxKernel (a⁻¹ • t) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h2 := isConvexApproxKernel_unitConvexApproxKernel.support_subset_closedBall hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos ha, inv_mul_le_iff₀ ha, mul_one] at h2
    linarith
  rw [moll, scaledConvexApproxKernel, ← had, h1, mul_zero]

private theorem convolution_moll (n : ℕ) (f : Vec 2 → ℝ) (x : Vec 2) :
    (moll n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = ∫ t, moll n t * f (x - t) :=
  rfl

/-- The derivative of a mollification, with the derivative on the mollifier. -/
private theorem fderiv_convolution_moll (n : ℕ) {f : Vec 2 → ℝ} (hf : LocallyIntegrable f)
    (x v : Vec 2) :
    fderiv ℝ (moll n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x v =
      ∫ y, fderiv ℝ (moll n) (x - y) v * f y := by
  have h1 : ContDiff ℝ 1 (moll n) := (contDiff_moll n).of_le (by exact_mod_cast le_top)
  have h2 := (hasCompactSupport_moll n).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) h1 hf x
  have h3 := ((hasCompactSupport_moll n).fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL (Vec 2))
    (h1.continuous_fderiv one_ne_zero) hf x
  rw [h2.fderiv, convolution_def, ContinuousLinearMap.integral_apply h3,
    ← integral_sub_left_eq_self (fun y => fderiv ℝ (moll n) (x - y) v * f y) volume x]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [sub_sub_cancel]
  rfl

private theorem ball_eq_axisCube {r : ℝ} (hr : 0 < r) :
    Metric.ball (0 : Vec 2) r = axisCube (fun _ => -r) (2 * r) := by
  rw [ball_pi _ hr, axisCube]
  congr 1
  funext j
  rw [Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add, show -r + 2 * r = r by ring]

private theorem memLp_ball_of_continuous {f : Vec 2 → ℝ} (hf : Continuous f) (r : ℝ) :
    MemLp f 2 (volume.restrict (Metric.ball (0 : Vec 2) r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec 2) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec 2) r).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
    (ae_of_all _ fun x hx => hC x (Metric.ball_subset_closedBall hx))

/-- The mean of `f` on a square is controlled by the oscillation, if `f` has mean zero on the
unit square. -/
private theorem eLpNorm_le_of_sub_const {f : Vec 2 → ℝ} (hf : Continuous f)
    (h0 : ∫ x in Metric.ball (0 : Vec 2) 1, f x = 0) {r : ℝ} (hr : 1 ≤ r) (c : ℝ) :
    eLpNorm f 2 (volume.restrict (Metric.ball (0 : Vec 2) r)) ≤
      eLpNorm (fun x => f x - c) 2 (volume.restrict (Metric.ball (0 : Vec 2) r)) *
        (1 + volume (Metric.ball (0 : Vec 2) r) ^ (1 / 2 : ℝ) *
          volume (Metric.ball (0 : Vec 2) r) ^ (1 / 2 : ℝ)) := by
  set μ := volume.restrict (Metric.ball (0 : Vec 2) r) with hμ
  set ν := volume.restrict (Metric.ball (0 : Vec 2) 1) with hν
  set V := volume (Metric.ball (0 : Vec 2) r) ^ (1 / 2 : ℝ) with hV
  set e := eLpNorm (fun x => f x - c) 2 μ with he
  have hνμ : ν ≤ μ := Measure.restrict_mono (Metric.ball_subset_ball hr) le_rfl
  have hfin : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hfc : Continuous fun x => f x - c := hf.sub continuous_const
  have hvol : 1 ≤ volume (Metric.ball (0 : Vec 2) 1) := by
    rw [ball_pi _ one_pos, volume_pi_pi]
    simp only [Pi.zero_apply, Real.volume_ball, Finset.prod_const]
    exact one_le_pow_of_one_le' (by norm_num) _
  have hc : ‖c‖ₑ ≤ e * V := by
    have hint : Integrable f ν :=
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec 2) 1)).mono_set
        Metric.ball_subset_closedBall
    have h1 : ∫ x, (f x - c) ∂ν = -(volume.real (Metric.ball (0 : Vec 2) 1) * c) := by
      rw [integral_sub hint (integrable_const c), h0, integral_const, measureReal_def,
        hν, Measure.restrict_apply_univ, zero_sub, smul_eq_mul, measureReal_def]
    have h2 : ‖c‖ₑ * volume (Metric.ball (0 : Vec 2) 1) = ‖∫ x, (f x - c) ∂ν‖ₑ := by
      rw [h1, enorm_neg, enorm_mul, mul_comm, measureReal_def,
        Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    calc ‖c‖ₑ ≤ ‖c‖ₑ * volume (Metric.ball (0 : Vec 2) 1) := le_mul_of_one_le_right' hvol
      _ ≤ eLpNorm (fun x => f x - c) 1 ν := by
        rw [h2, eLpNorm_one_eq_lintegral_enorm hfc.aestronglyMeasurable]
        exact enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm (fun x => f x - c) 2 ν * ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal -
          1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hfc.aestronglyMeasurable
      _ ≤ e * V := by
        refine mul_le_mul' (eLpNorm_mono_measure _ hνμ) ?_
        have h12 : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by
          rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]
          norm_num
        rw [h12, hν, Measure.restrict_apply_univ, hV]
        exact ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball hr)) (by norm_num)
  have h3 : eLpNorm (fun _ : Vec 2 => c) 2 μ = ‖c‖ₑ * V := by
    rw [eLpNorm_const' c two_ne_zero ENNReal.ofNat_ne_top, hμ, Measure.restrict_apply_univ, hV]
    norm_num
  have h4 : f = (fun x => f x - c) + fun _ => c := by
    funext x
    simp
  calc eLpNorm f 2 μ = eLpNorm ((fun x => f x - c) + fun _ => c) 2 μ := by rw [← h4]
    _ ≤ e + eLpNorm (fun _ : Vec 2 => c) 2 μ :=
      eLpNorm_add_le one_le_two
    _ ≤ e + e * V * V := by
      rw [h3]
      gcongr
    _ = e * (1 + V * V) := by rw [mul_add, mul_one, mul_assoc]

/-- Poincaré's inequality for a `C¹` function on a centred square. -/
private theorem poincare_ball {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ f : Vec 2 → ℝ, ContDiff ℝ 1 f → ∃ c : ℝ,
      eLpNorm (fun x => f x - c) 2 (volume.restrict (Metric.ball (0 : Vec 2) r)) ≤
        ENNReal.ofReal C * ∑ i : Fin 2,
          eLpNorm (fun x => fderiv ℝ f x (basisVec i)) 2
            (volume.restrict (Metric.ball (0 : Vec 2) r)) := by
  refine ⟨unitMeanZeroPoincareConst 2 * (2 * r), fun f hf => ?_⟩
  rw [ball_eq_axisCube hr]
  set Q : Set (Vec 2) := axisCube (fun _ => -r) (2 * r) with hQ
  have hreg : IsSobolevRegularDomain Q :=
    ⟨(isOpen_axisCube _ _).measurableSet, isBoundedDomain_axisCube _ _⟩
  set h := H1Function.ofContDiffOnIsSobolevRegularDomain hreg hf with hh
  have : IsFiniteMeasure (volumeMeasureOn Q) := by
    simpa [volumeMeasureOn] using hreg.isFiniteMeasure_restrict_volume
  refine ⟨integralAverage Q h.toFun, ?_⟩
  have h1 := scaled_meanZero_poincare (fun _ => -r) (mul_pos two_pos hr) h
  have h2 : h.subAverage.toFun = fun x => f x - integralAverage Q h.toFun :=
    funext fun x => H1Function.subAverage_apply h x
  have h3 : ∀ i, eLpNorm (fun x => h.grad x i) 2 (volumeMeasureOn Q) ≠ ∞ := fun i =>
    (h.gradMemL2 i).eLpNorm_ne_top
  have h4 : eLpNorm h.subAverage.toFun 2 (volumeMeasureOn Q) ≠ ∞ :=
    h.subAverage.memL2.eLpNorm_ne_top
  have h5 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_toReal h4, ENNReal.ofReal_mul' (Finset.sum_nonneg fun _ _ =>
    ENNReal.toReal_nonneg), ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg] at h5
  rw [h2] at h5
  refine h5.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  exact ENNReal.ofReal_toReal (h3 i)

/-- A curl-free field of `L²_loc` is a weak gradient. -/
private theorem exists_potential {F : Fin 2 → Vec 2 → ℝ}
    (hF : ∀ i, ∀ K : Set (Vec 2), IsCompact K → MemLp (F i) 2 (volume.restrict K))
    (hcurl : ∀ φ : Vec 2 → ℝ, IsLocalTest Set.univ φ →
      ∫ x, F 0 x * fderiv ℝ φ x (basisVec 1) = ∫ x, F 1 x * fderiv ℝ φ x (basisVec 0)) :
    ∃ σ : Vec 2 → ℝ,
      (∀ K : Set (Vec 2), IsCompact K → MemLp σ 2 (volume.restrict K)) ∧
        HasWeakGradientOn Set.univ σ (fun x i => F i x) := by
  have hloc : ∀ i, LocallyIntegrable (F i) := by
    intro i
    refine locallyIntegrable_iff.2 fun K hK => ?_
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (hF i K hK).integrable one_le_two
  -- the mollified field
  set G : ℕ → Fin 2 → Vec 2 → ℝ :=
    fun n i => moll n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F i with hG
  have hGs : ∀ n i, ContDiff ℝ (⊤ : ℕ∞) (G n i) := fun n i =>
    (hasCompactSupport_moll n).contDiff_convolution_left _ (contDiff_moll n) (hloc i)
  have hGd : ∀ n i, Differentiable ℝ (G n i) := fun n i =>
    (hGs n i).differentiable (by simp)
  have hGc : ∀ n i, Continuous (G n i) := fun n i => (hGs n i).continuous
  -- it is closed
  have hclosed : ∀ n x, fderiv ℝ (G n 0) x (basisVec 1) = fderiv ℝ (G n 1) x (basisVec 0) := by
    intro n x
    set φ : Vec 2 → ℝ := fun y => moll n (x - y) with hφ
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (contDiff_moll n).comp (contDiff_const.sub contDiff_id)
    have hsupp : HasCompactSupport φ :=
      (hasCompactSupport_moll n).comp_homeomorph (Homeomorph.subLeft x)
    have hd : ∀ y v, fderiv ℝ φ y v = -fderiv ℝ (moll n) (x - y) v := by
      intro y v
      have h1 : HasFDerivAt (fun y : Vec 2 => x - y) (-ContinuousLinearMap.id ℝ (Vec 2)) y :=
        (hasFDerivAt_id y).const_sub x
      have h2 := (((contDiff_moll n).differentiable (by simp)) (x - y)).hasFDerivAt
      have h3 : HasFDerivAt φ
          ((fderiv ℝ (moll n) (x - y)).comp (-ContinuousLinearMap.id ℝ (Vec 2))) y :=
        h2.comp y h1
      rw [h3.fderiv, ContinuousLinearMap.comp_apply, _root_.neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
    have h4 := hcurl φ ⟨hsmooth, hsupp, Set.subset_univ _⟩
    simp only [hd, mul_neg, integral_neg, neg_inj] at h4
    rw [hG]
    dsimp only
    rw [fderiv_convolution_moll n (hloc 0), fderiv_convolution_moll n (hloc 1)]
    simpa only [mul_comm] using h4
  -- potentials
  have hpot : ∀ n, ∃ v : Vec 2 → ℝ, ∀ x, HasFDerivAt v
      (G n 0 x • coord 0 + G n 1 x • coord 1) x := by
    intro n
    set ω : Vec 2 → Vec 2 →L[ℝ] ℝ := fun x =>
      G n 0 x • coord 0 + G n 1 x • coord 1 with hω
    have hdω : ∀ a, HasFDerivAt ω
        ((fderiv ℝ (G n 0) a).smulRight (coord 0) +
          (fderiv ℝ (G n 1) a).smulRight (coord 1)) a := fun a =>
      ((hGd n 0 a).hasFDerivAt.smul_const (coord 0)).add
        ((hGd n 1 a).hasFDerivAt.smul_const (coord 1))
    have hsplit : ∀ (L : Vec 2 →L[ℝ] ℝ) (w : Vec 2),
        L w = w 0 * L (basisVec 0) + w 1 * L (basisVec 1) := by
      intro L w
      have hw : w = w 0 • basisVec 0 + w 1 • basisVec 1 := by
        funext j
        fin_cases j <;> simp [basisVec_apply]
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨v, hv⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric (ω := ω)
      isOpen_univ (fun a _ => (hdω a).differentiableAt.differentiableWithinAt) fun a _ y z => by
        rw [(hdω a).fderiv]
        simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
          _root_.smul_apply, coord, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [hsplit (fderiv ℝ (G n 0) a) y, hsplit (fderiv ℝ (G n 1) a) y,
          hsplit (fderiv ℝ (G n 0) a) z, hsplit (fderiv ℝ (G n 1) a) z, hclosed n a]
        ring
    exact ⟨v, fun x => hv x (Set.mem_univ x)⟩
  choose v hv using hpot
  have hvc : ∀ n, ContDiff ℝ 1 (v n) := by
    intro n
    refine contDiff_one_iff_fderiv.2 ⟨fun x => (hv n x).differentiableAt, ?_⟩
    rw [funext fun x => (hv n x).fderiv]
    exact ((hGc n 0).smul continuous_const).add ((hGc n 1).smul continuous_const)
  set B1 : Set (Vec 2) := Metric.ball 0 1 with hB1
  set u : ℕ → Vec 2 → ℝ := fun n x => v n x - (∫ y in B1, v n y) / volume.real B1 with hu
  have huc : ∀ n, ContDiff ℝ 1 (u n) := fun n => (hvc n).sub contDiff_const
  have hud : ∀ n x i, fderiv ℝ (u n) x (basisVec i) = G n i x := by
    intro n x i
    have h1 : HasFDerivAt (u n)
        (G n 0 x • coord 0 + G n 1 x • coord 1) x :=
      (hv n x).sub_const _
    rw [h1.fderiv]
    fin_cases i <;> simp [basisVec_apply]
  have hB1pos : volume.real B1 ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
      measure_ball_lt_top.ne).ne'
  have hint : ∀ f : Vec 2 → ℝ, Continuous f → IntegrableOn f B1 := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec 2) 1)).mono_set
      Metric.ball_subset_closedBall
  have hmean : ∀ n, ∫ x in B1, u n x = 0 := by
    intro n
    have : IsFiniteMeasure (volume.restrict B1) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    rw [hu]
    dsimp only
    rw [integral_sub (hint _ (hvc n).continuous) (integrable_const _), setIntegral_const,
      smul_eq_mul, mul_div_cancel₀ _ hB1pos, sub_self]
  -- the limit on the square of radius `k + 1`
  set μ : ℕ → Measure (Vec 2) := fun k => volume.restrict (Metric.ball 0 (k + 1)) with hμ
  have hfin : ∀ k, IsFiniteMeasure (μ k) := fun k =>
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have huL : ∀ k n, MemLp (u n) 2 (μ k) := fun k n =>
    memLp_ball_of_continuous (huc n).continuous _
  have hGlim : ∀ k i, Tendsto (fun n => eLpNorm (fun x => G n i x - F i x) 2 (μ k)) atTop
      (𝓝 0) := by
    intro k i
    set B : Set (Vec 2) := Metric.ball 0 (k + 2) with hB
    set H := B.indicator (F i) with hH
    have hHL : MemLp H 2 volume :=
      (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).2
        ((hF i _ (isCompact_closedBall (0 : Vec 2) (k + 2))).mono_measure
          (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
    have h1 := tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel
      isConvexApproxKernel_unitConvexApproxKernel one_le_two ENNReal.ofNat_ne_top hHL one_pos
      tendsto_unitConvexApproxScale_zero (Eventually.of_forall fun n => by
        rw [unitConvexApproxScale]
        positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => bot_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_restrict_le _ _ _ _)
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxB : x ∈ B := by
      rw [hB, Metric.mem_ball, dist_zero_right]
      linarith
    have h2 : H x = F i x := Set.indicator_of_mem hxB _
    have h3 : G n i x = (moll n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) x := by
      change (moll n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F i) x = _
      rw [convolution_moll, convolution_moll]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : 1 < ‖t‖
      · simp [moll_eq_zero n ht]
      · have htB : x - t ∈ B := by
          rw [hB, Metric.mem_ball, dist_zero_right]
          have := norm_sub_le x t
          linarith [not_lt.1 ht]
        have h4 : H (x - t) = F i (x - t) := Set.indicator_of_mem htB _
        dsimp only
        rw [h4]
    dsimp only
    rw [h3, h2]
    rfl
  have hcauchy : ∀ k, ∃ w : Vec 2 → ℝ, StronglyMeasurable w ∧ MemLp w 2 (μ k) ∧
      Tendsto (fun n => eLpNorm (fun x => u n x - w x) 2 (μ k)) atTop (𝓝 0) := by
    intro k
    have hr : (1 : ℝ) ≤ k + 1 := by
      have := k.cast_nonneg (α := ℝ)
      linarith
    obtain ⟨C, hC⟩ := poincare_ball (zero_lt_one.trans_le hr)
    set V := volume (Metric.ball (0 : Vec 2) (k + 1)) ^ (1 / 2 : ℝ) with hV
    have hVtop : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
    set D := ENNReal.ofReal C * (1 + V * V) with hD
    have hDtop : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hVtop hVtop⟩)
    set a : ℕ → ℝ≥0∞ := fun n => ∑ i : Fin 2, eLpNorm (fun x => G n i x - F i x) 2 (μ k)
      with ha
    have ha0 : Tendsto a atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hGlim k i
      rwa [Finset.sum_const_zero] at this
    have hbound : ∀ n m, eLpNorm (fun x => u n x - u m x) 2 (μ k) ≤ D * (a n + a m) := by
      intro n m
      set f : Vec 2 → ℝ := fun x => u n x - u m x with hf
      have hfc : ContDiff ℝ 1 f := (huc n).sub (huc m)
      obtain ⟨c, hc⟩ := hC f hfc
      have h0 : ∫ x in B1, f x = 0 := by
        rw [hf, integral_sub (hint _ (huc n).continuous) (hint _ (huc m).continuous), hmean,
          hmean, sub_zero]
      have h1 := eLpNorm_le_of_sub_const hfc.continuous h0 hr c
      have h2 : ∀ i, eLpNorm (fun x => fderiv ℝ f x (basisVec i)) 2 (μ k) ≤
          eLpNorm (fun x => G n i x - F i x) 2 (μ k) +
            eLpNorm (fun x => G m i x - F i x) 2 (μ k) := by
        intro i
        have h3 : (fun x => fderiv ℝ f x (basisVec i)) =
            (fun x => G n i x - F i x) - fun x => G m i x - F i x := by
          funext x
          have h4 : fderiv ℝ f x = fderiv ℝ (u n) x - fderiv ℝ (u m) x :=
            fderiv_sub ((huc n).differentiable one_ne_zero x)
              ((huc m).differentiable one_ne_zero x)
          rw [h4, _root_.sub_apply, hud, hud, Pi.sub_apply, sub_sub_sub_cancel_right]
        rw [h3]
        exact eLpNorm_sub_le one_le_two
      calc eLpNorm f 2 (μ k)
          ≤ eLpNorm (fun x => f x - c) 2 (μ k) * (1 + V * V) := h1
        _ ≤ (ENNReal.ofReal C * (a n + a m)) * (1 + V * V) := by
          gcongr
          refine hc.trans (mul_le_mul' le_rfl ?_)
          rw [ha]
          dsimp only
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => h2 i
        _ = D * (a n + a m) := by rw [hD, mul_right_comm]
    set U : ℕ → Lp ℝ 2 (μ k) := fun n => (huL k n).toLp (u n) with hU
    have hUc : CauchySeq U := by
      refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
      have h1 : Tendsto (fun n => D * (a n + a n)) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ha0.add ha0) (Or.inr hDtop)
        rwa [add_zero, mul_zero] at this
      have h2 : Tendsto (fun n => D * a n) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul ha0 (Or.inr hDtop)
        rwa [mul_zero] at this
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (h2.eventually_lt_const (ENNReal.half_pos hε.ne'))
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [hU]
      dsimp only
      rw [Lp.edist_toLp_toLp]
      refine (hbound m n).trans_lt ?_
      rw [mul_add, ← ENNReal.add_halves ε]
      exact ENNReal.add_lt_add (hN m hm) (hN n hn)
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hUc
    refine ⟨w, Lp.stronglyMeasurable w, Lp.memLp w, ?_⟩
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hw).congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(huL k n).coeFn_toLp] with x hx
    change U n x - w x = u n x - w x
    rw [hx]
  choose w hwm hwL hwlim using hcauchy
  have hcompat : ∀ k l, k ≤ l → w k =ᵐ[μ k] w l := by
    intro k l hkl
    have hmono : μ k ≤ μ l := by
      refine Measure.restrict_mono (Metric.ball_subset_ball ?_) le_rfl
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith
    have h1 : eLpNorm (fun x => w k x - w l x) 2 (μ k) ≤ 0 := by
      have h2 := (hwlim k).add (hwlim l)
      rw [add_zero] at h2
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds h2 fun n => ?_
      have h3 : (fun x => w k x - w l x) =
          (fun x => u n x - w l x) - fun x => u n x - w k x := by
        funext x
        simp
      have hm : ∀ j, AEStronglyMeasurable (fun x => u n x - w j x) (μ k) := fun j =>
        ((huc n).continuous.stronglyMeasurable.sub (hwm j)).aestronglyMeasurable
      rw [h3, add_comm]
      exact (eLpNorm_sub_le one_le_two).trans
        (add_le_add (eLpNorm_mono_measure _ hmono) le_rfl)
    have h4 := (eLpNorm_eq_zero_iff (μ := μ k) (p := 2) two_ne_zero).1 (le_antisymm h1 bot_le)
    filter_upwards [h4] with x hx
    exact sub_eq_zero.1 hx
  -- the function
  set σ : Vec 2 → ℝ := fun x => w ⌊‖x‖⌋₊ x with hσ
  have hσm : Measurable σ := by
    have h1 : Measurable fun p : ℕ × Vec 2 => w p.1 p.2 :=
      measurable_from_prod_countable_right fun k => (hwm k).measurable
    exact h1.comp (((Measurable.nat_floor measurable_norm)).prodMk measurable_id)
  have hσw : ∀ k, σ =ᵐ[μ k] w k := by
    intro k
    have h1 : ∀ᵐ x ∂(μ k), ∀ m, m ≤ k → x ∈ Metric.ball (0 : Vec 2) (m + 1) → w m x = w k x := by
      refine ae_all_iff.2 fun m => ?_
      by_cases hm : m ≤ k
      · have h2 := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 (hcompat m k hm)
        filter_upwards [ae_restrict_of_ae h2] with x hx
        exact fun _ => hx
      · exact ae_of_all _ fun x h => absurd h hm
    filter_upwards [h1, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxk
    rw [Metric.mem_ball, dist_zero_right] at hxk
    refine hx _ ?_ ?_
    · exact Nat.lt_succ_iff.1 ((Nat.floor_lt (norm_nonneg x)).2 (by exact_mod_cast hxk))
    · rw [Metric.mem_ball, dist_zero_right]
      exact Nat.lt_floor_add_one _
  have hcover : ∀ K : Set (Vec 2), IsCompact K → ∃ k : ℕ, K ⊆ Metric.ball 0 (k + 1) := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    refine ⟨⌈r⌉₊, hr.trans (Metric.ball_subset_ball ?_)⟩
    linarith [Nat.le_ceil r]
  refine ⟨σ, fun K hK => ?_, fun i φ hφ hφc _ => ?_⟩
  · obtain ⟨k, hk⟩ := hcover K hK
    exact ((hwL k).ae_eq (hσw k).symm).mono_measure (Measure.restrict_mono hk le_rfl)
  · rw [Measure.restrict_univ]
    obtain ⟨k, hk⟩ := hcover (tsupport φ) hφc
    have hzero : ∀ x, x ∉ Metric.ball (0 : Vec 2) (k + 1) →
        φ x = 0 ∧ fderiv ℝ φ x (basisVec i) = 0 := by
      intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (hk h)
      refine ⟨image_eq_zero_of_notMem_tsupport hx', ?_⟩
      rw [fderiv_of_notMem_tsupport ℝ hx', _root_.zero_apply]
    set ψ : Vec 2 → ℝ := fun x => fderiv ℝ φ x (basisVec i) with hψ
    have hψc : Continuous ψ :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψs : HasCompactSupport ψ := hφc.fderiv_apply ℝ _
    have hψL : MemLp ψ 2 (μ k) := (hψc.memLp_of_hasCompactSupport hψs).restrict _
    have hφL : MemLp φ 2 (μ k) := (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
    -- passage to the limit in `L²`
    have hpass : ∀ (f : ℕ → Vec 2 → ℝ) (g h : Vec 2 → ℝ), (∀ n, MemLp (f n) 2 (μ k)) →
        MemLp g 2 (μ k) → MemLp h 2 (μ k) →
        Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 (μ k)) atTop (𝓝 0) →
        Tendsto (fun n => ∫ x, f n x * h x ∂(μ k)) atTop (𝓝 (∫ x, g x * h x ∂(μ k))) := by
      intro f g h hf hg hh hlim
      refine tendsto_integral_of_L1' _
        (Eventually.of_forall fun n => (hf n).integrable_mul hh) ?_
      have h1 : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 (μ k) * eLpNorm h 2 (μ k))
          atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const hlim (Or.inr hh.eLpNorm_ne_top)
        rwa [zero_mul] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => bot_le) fun n => ?_
      have h2 : (fun x => f n x * h x) - (fun x => g x * h x) =
          (fun x => f n x - g x) • h := by
        funext x
        simp [sub_mul]
      rw [h2]
      exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        ((hf n).sub hg).aestronglyMeasurable hh.aestronglyMeasurable
    have hFL : MemLp (F i) 2 (μ k) :=
      (hF i _ (isCompact_closedBall (0 : Vec 2) (k + 1))).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have hGL : ∀ n, MemLp (G n i) 2 (μ k) := fun n => memLp_ball_of_continuous (hGc n i) _
    have hlim1 := hpass u (w k) ψ (huL k) (hwL k) hψL (hwlim k)
    have hlim2 := hpass (fun n => G n i) (F i) φ hGL hFL hφL (hGlim k i)
    have hn : ∀ n, ∫ x, u n x * ψ x ∂(μ k) = -∫ x, G n i x * φ x ∂(μ k) := by
      intro n
      have h1 := HasWeakPartialDerivOn.of_contDiff (U := Set.univ) (i := i) (huc n) φ hφ hφc
        (Set.subset_univ _)
      simp only [hud, Measure.restrict_univ] at h1
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hψ]
          dsimp only
          rw [(hzero x hx).2, mul_zero],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [(hzero x hx).1, mul_zero]]
      exact h1
    have hfinal : ∫ x, w k x * ψ x ∂(μ k) = -∫ x, F i x * φ x ∂(μ k) :=
      tendsto_nhds_unique (hlim1.congr hn) hlim2.neg
    have h1 : ∫ x, σ x * ψ x = ∫ x, w k x * ψ x ∂(μ k) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 (k + 1))
        fun x hx => by
          rw [hψ]
          dsimp only
          rw [(hzero x hx).2, mul_zero]]
      refine integral_congr_ae ?_
      filter_upwards [hσw k] with x hx
      rw [hx]
    have h2 : ∫ x, F i x * φ x = ∫ x, F i x * φ x ∂(μ k) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hzero x hx).1, mul_zero]).symm
    rw [h1, h2]
    exact hfinal

end P6

open P6 in
/-- The stream function of a divergence-free field. -/
theorem StreamFunction.proof : StreamFunction.Stmt := by
  intro g hg hdiv
  have hcomp : ∀ i : Fin 2, ∀ K : Set (Vec 2), IsCompact K →
      MemLp (fun x => g x i) 2 (volume.restrict K) := fun i K hK =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp_memLp' (hg K hK)
  set F : Fin 2 → Vec 2 → ℝ := ![fun x => g x 1, fun x => -g x 0] with hF
  have hFL : ∀ i, ∀ K : Set (Vec 2), IsCompact K → MemLp (F i) 2 (volume.restrict K) := by
    intro i K hK
    fin_cases i
    · exact hcomp 1 K hK
    · exact (hcomp 0 K hK).neg
  obtain ⟨σ, hσ, hgrad⟩ := exists_potential hFL fun φ hφ => by
    have hint : ∀ i j : Fin 2, Integrable fun x => g x i * fderiv ℝ φ x (basisVec j) := by
      intro i j
      have h1 : Continuous fun x => fderiv ℝ φ x (basisVec j) :=
        (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      have h2 : HasCompactSupport fun x => fderiv ℝ φ x (basisVec j) :=
        hφ.hasCompactSupport.fderiv_apply ℝ _
      have h3 : IntegrableOn (fun x => g x i * fderiv ℝ φ x (basisVec j))
          (tsupport fun x => fderiv ℝ φ x (basisVec j)) :=
        (hcomp i _ h2).integrable_mul ((h1.memLp_of_hasCompactSupport (p := 2) h2).restrict _)
      refine h3.integrable_of_forall_notMem_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have h4 := hdiv φ hφ
    have h5 : (fun x => vecDot (g x) (grad φ x)) = fun x =>
        g x 0 * fderiv ℝ φ x (basisVec 0) + g x 1 * fderiv ℝ φ x (basisVec 1) := by
      funext x
      rw [vecDot, Fin.sum_univ_two]
      rfl
    rw [h5, integral_add (hint 0 0) (hint 1 1)] at h4
    change ∫ x, g x 1 * fderiv ℝ φ x (basisVec 1) =
      ∫ x, -g x 0 * fderiv ℝ φ x (basisVec 0)
    simp only [neg_mul, integral_neg]
    linarith
  refine ⟨σ, fun x i => F i x, ⟨fun K hK _ => hσ K hK,
    fun K hK _ => memLp_pi_iff.2 fun i => hFL i K hK, hgrad⟩, ae_of_all _ fun x => ?_⟩
  funext i
  fin_cases i <;> simp [matVecMul, rot, hF, Fin.sum_univ_two]

end HDHC.Plane
