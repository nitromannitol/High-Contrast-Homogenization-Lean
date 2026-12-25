import HDHCPlane.Proofs.Kernel.BumpKernel.Basic
import HDHCPlane.Proofs.Kernel.HeatPotential.Derivatives
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# `∇(f * g_{r²})(y) = ∫ (∫ β_s(x - y) ∇f(x) dx) μ_r(ds)`

Helpers for `HeatPotential.Stmt` (ii): the weak derivative against `C¹` test functions, the
differentiated mixture formula, and Fubini. The sign of `∂_j β_s(z)` does not depend on `s`, so `∫
|∂_j β_s(z)| μ_r(ds) = |∂_j g_{r²}(z)|`.
-/

open MeasureTheory Set Filter Convolution
open scoped Topology ContDiff

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ r : ℝ}

/-- The weak derivative of an `H¹_loc` function, tested against `C¹` functions of compact
support. -/
theorem integral_mul_fderiv_of_contDiff_one {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}
    (hu : IsH1Loc Set.univ u du) {φ : Vec 2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (j : Fin 2) :
    ∫ x, u x * fderiv ℝ φ x (Pi.single j 1) = -∫ x, du x j * φ x := by
  set b : ℕ → ContDiffBump (0 : Vec 2) := fun n =>
    ⟨1 / (n + 2), 1 / (n + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩ with hb
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set ψ : ℕ → Vec 2 → ℝ := fun n =>
    (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ with hψ
  set δ : Vec 2 → ℝ := fun x => fderiv ℝ φ x (Pi.single j 1) with hδ
  have hδc : Continuous δ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hδs : HasCompactSupport δ := hc.fderiv_apply ℝ (Pi.single j 1)
  have hsm (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
      hφ.continuous.locallyIntegrable
  have hcs (n : ℕ) : HasCompactSupport (ψ n) :=
    (b n).hasCompactSupport_normed.convolution _ hc
  have hder (n : ℕ) (x : Vec 2) : fderiv ℝ (ψ n) x (Pi.single j 1) =
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] δ) x := by
    have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (((b n).continuous_normed (μ := volume)).locallyIntegrable) hφ x
    rw [(h1 : HasFDerivAt (ψ n) _ x).fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (((b n).continuous_normed (μ := volume)).locallyIntegrable) (hc.fderiv ℝ)
      (hφ.continuous_fderiv one_ne_zero)
      x (Pi.single j 1)
  -- uniform bounds and supports
  have bound (g : Vec 2 → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) :
      ∃ M : ℝ, ∀ n x, ‖((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤
        (Metric.cthickening 1 (tsupport g)).indicator (fun _ => M) x := by
    obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hg
    refine ⟨M, fun n x => ?_⟩
    by_cases hx : x ∈ Metric.cthickening 1 (tsupport g)
    · rw [indicator_of_mem hx, convolution_def]
      refine (norm_integral_le_of_norm_le ((b n).integrable_normed.mul_const M)
        (ae_of_all _ fun z => ?_)).trans (le_of_eq ?_)
      · rw [ContinuousLinearMap.lsmul_apply, norm_smul,
          Real.norm_of_nonneg ((b n).nonneg_normed z)]
        exact mul_le_mul_of_nonneg_left (hM _) ((b n).nonneg_normed z)
      · rw [integral_mul_const, (b n).integral_normed, one_mul]
    · rw [indicator_of_notMem hx, convolution_def]
      refine le_of_eq (norm_eq_zero.2 (integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)))
      dsimp only
      rw [ContinuousLinearMap.lsmul_apply, Pi.zero_apply, smul_eq_zero]
      by_contra h
      rw [not_or] at h
      refine hx (Metric.mem_cthickening_of_dist_le x (x - z) 1 (tsupport g)
        (subset_tsupport _ h.2) ?_)
      have h1 : z ∈ Metric.ball (0 : Vec 2) (b n).rOut := by
        rw [← (b n).support_normed_eq (μ := volume)]
        exact h.1
      rw [mem_ball_zero_iff] at h1
      have h2 : (b n).rOut ≤ 1 := by
        change 1 / ((n : ℝ) + 1) ≤ 1
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      rw [dist_eq_norm, sub_sub_cancel]
      exact h1.le.trans h2
  have limit (v g : Vec 2 → ℝ) (hv : ∀ K : Set (Vec 2), IsCompact K → MemLp v 2 (volume.restrict K))
      (hvm : AEStronglyMeasurable v volume) (hg : Continuous g) (hgs : HasCompactSupport g) :
      Tendsto (fun n => ∫ x, v x *
          ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        atTop (𝓝 (∫ x, v x * g x)) := by
    obtain ⟨M, hM⟩ := bound g hg hgs
    set K := Metric.cthickening 1 (tsupport g) with hK
    have hKc : IsCompact K := IsCompact.cthickening hgs
    have hfin : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    have hvi : IntegrableOn v K := (hv K hKc).integrable one_le_two
    have hmaj : Integrable fun x => ‖v x‖ * K.indicator (fun _ => M) x := by
      have e : (fun x => ‖v x‖ * K.indicator (fun _ => M) x) =
          K.indicator fun x => ‖v x‖ * M := by
        funext x
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, indicator_of_mem hx]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
      rw [e, integrable_indicator_iff hKc.measurableSet]
      exact hvi.norm.mul_const M
    refine tendsto_integral_of_dominated_convergence _ (fun n => hvm.mul ?_) hmaj
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact ((b n).hasCompactSupport_normed.continuous_convolution_left _
        (b n).continuous_normed hg.locallyIntegrable).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM n x) (norm_nonneg _)
    · exact (ContDiffBump.convolution_tendsto_right_of_continuous hr hg x).const_mul _
  have hsm' (v : Vec 2 → ℝ)
      (hv : ∀ K : Set (Vec 2), IsCompact K → MemLp v 2 (volume.restrict K)) :
      AEStronglyMeasurable v volume := by
    have hU : ⋃ n : ℕ, Metric.closedBall (0 : Vec 2) n = univ := Metric.iUnion_closedBall_nat _
    have : AEStronglyMeasurable v (volume.restrict (⋃ n : ℕ, Metric.closedBall (0 : Vec 2) n)) :=
      AEStronglyMeasurable.iUnion fun n =>
        (hv _ (isCompact_closedBall (0 : Vec 2) n)).aestronglyMeasurable
    rwa [hU, Measure.restrict_univ] at this
  have hu2 : ∀ K : Set (Vec 2), IsCompact K → MemLp u 2 (volume.restrict K) := fun K hK =>
    hu.memL2 K hK (subset_univ _)
  have hdu2 : ∀ K : Set (Vec 2), IsCompact K → MemLp (fun x => du x j) 2 (volume.restrict K) :=
    fun K hK => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp_memLp'
      (hu.gradMemL2 K hK (subset_univ _))
  have h1 := limit u δ hu2 (hsm' u hu2) hδc hδs
  have h2 := (limit (fun x => du x j) φ hdu2 (hsm' _ hdu2) hφ.continuous hc).neg
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have := hu.hasWeakGradient j (ψ n) (hsm n) (hcs n) (subset_univ _)
  rw [Measure.restrict_univ] at this
  simp only [hder] at this
  exact this.symm

/-- The weight in `∂_j β_s(z) = -w_s(z) (𝐪⁻² z)_j`. -/
noncomputable def bumpWeight (q : Mat 2) (z : Vec 2) (s : ℝ) : ℝ :=
  24 / (Real.pi * s ^ 4 * q.det) * max 0 (1 - gaugeSq q z / s ^ 2) ^ 2

theorem bumpWeight_nonneg (hd : 0 < q.det) (z : Vec 2) (s : ℝ) : 0 ≤ bumpWeight q z s := by
  refine mul_nonneg (div_nonneg (by norm_num) ?_) (sq_nonneg _)
  have : 0 ≤ s ^ 4 := by positivity
  positivity

theorem grad_bump_eq (h : IsShape q Λ) (s : ℝ) (z : Vec 2) (j : Fin 2) :
    grad (bump q s) z j = -(bumpWeight q z s * invSq q z j) := by
  rw [grad_bump h]
  rfl

/-- `∫ w_s(z) μ_r(ds) = g_{r²}(z) / (2 r²)`. -/
theorem integral_bumpWeight (hd : 0 < q.det) (hr : 0 < r) (z : Vec 2) :
    Integrable (bumpWeight q z) (mixLaw r) ∧
      ∫ s, bumpWeight q z s ∂(mixLaw r) = gauss q (r ^ 2) z / (2 * r ^ 2) := by
  set u := gaugeSq q z / (4 * r ^ 2) with hu
  have hu0 : 0 ≤ u := div_nonneg (gaugeSq_nonneg _ _) (by positivity)
  have hm : Measurable (bumpWeight q z) := by
    unfold bumpWeight
    fun_prop
  have key : ∀ τ : ℝ, 0 < τ → τ ^ 4 * Real.exp (-τ) / 24 * bumpWeight q z (2 * r * √τ) =
      (16 * Real.pi * r ^ 4 * q.det)⁻¹ * (max 0 (τ - u) ^ 2 * Real.exp (-τ)) := by
    intro τ hτ
    have hs : (2 * r * √τ) ^ 2 = 4 * r ^ 2 * τ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
    have hs4 : (2 * r * √τ) ^ 4 = 16 * r ^ 4 * τ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, hs]; ring
    have h1 : gaugeSq q z / (4 * r ^ 2 * τ) = u / τ := by rw [hu, div_div]
    unfold bumpWeight
    rw [hs, hs4, h1, ← max_one_sub_div_mul (u := u) hτ]
    have := Real.pi_ne_zero
    have := hr.ne'
    have := hτ.ne'
    have := hd.ne'
    field_simp
  have := integral_mixLaw_eq hu0 (n := 2) two_ne_zero hm key
  refine ⟨this.1, this.2.trans ?_⟩
  have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have he : Real.exp (-u) = Real.exp (-gaugeSq q z / (4 * r ^ 2)) := by rw [hu, neg_div]
  rw [h2, he, gauss]
  have := Real.pi_ne_zero
  have := hr.ne'
  have := hd.ne'
  field_simp
  ring

/-- The mixture formula for the gradient of `f * g_{r²}`. -/
theorem integral_mul_grad_gauss_eq_mixLaw (h : IsShape q Λ) {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}
    (hu : IsH1Loc Set.univ u du) (hum : Moderate u) (hr : 0 < r) (y : Vec 2) (j : Fin 2) :
    Integrable (fun s => ∫ x, bump q s (x - y) * du x j) (mixLaw r) ∧
      ∫ x, u x * grad (gauss q (r ^ 2)) (y - x) j =
        ∫ s, (∫ x, bump q s (x - y) * du x j) ∂(mixLaw r) := by
  have hd := det_pos' h
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set H : ℝ → Vec 2 → ℝ := fun s x => u x * -(bumpWeight q (y - x) s * invSq q (y - x) j) with hH
  have hgrad (z : Vec 2) : grad (gauss q (r ^ 2)) z j =
      -(gauss q (r ^ 2) z / (2 * r ^ 2) * invSq q z j) := by
    rw [grad_gauss h]
    ring
  have hsec (x : Vec 2) : Integrable (fun s => H s x) (mixLaw r) ∧
      ∫ s, H s x ∂(mixLaw r) = u x * grad (gauss q (r ^ 2)) (y - x) j := by
    have h1 := integral_bumpWeight hd hr (y - x)
    refine ⟨((h1.1.mul_const _).neg).const_mul _, ?_⟩
    rw [hgrad, hH]
    dsimp only
    rw [integral_const_mul, integral_neg, integral_mul_const, h1.2]
  have hnorm (x : Vec 2) : ∫ s, ‖H s x‖ ∂(mixLaw r) =
      ‖grad (gauss q (r ^ 2)) (y - x) j * u x‖ := by
    have h1 := integral_bumpWeight hd hr (y - x)
    have e : (fun s => ‖H s x‖) =
        fun s => bumpWeight q (y - x) s * (|u x| * |invSq q (y - x) j|) := by
      funext s
      rw [hH]
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (bumpWeight_nonneg hd _ _)]
      ring
    have hg : 0 ≤ gauss q (r ^ 2) (y - x) / (2 * r ^ 2) :=
      div_nonneg (gauss_nonneg h hr2 _) (by positivity)
    rw [e, integral_mul_const, h1.2, hgrad, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg hg]
    ring
  have hHm : AEStronglyMeasurable (Function.uncurry H) ((mixLaw r).prod volume) := by
    have h1 : Measurable fun p : ℝ × Vec 2 => bumpWeight q (y - p.2) p.1 := by
      have := (continuous_gaugeSq q).measurable
      unfold bumpWeight
      fun_prop
    have h2 : Measurable fun p : ℝ × Vec 2 => invSq q (y - p.2) j := by
      have hc : Continuous fun z : Vec 2 => invSq q z j := by
        unfold invSq matVecMul
        fun_prop
      exact hc.measurable.comp (measurable_const.sub measurable_snd)
    exact hum.1.comp_snd.mul (h1.mul h2).neg.aestronglyMeasurable
  have hint : Integrable (Function.uncurry H) ((mixLaw r).prod volume) := by
    rw [integrable_prod_iff' hHm]
    refine ⟨ae_of_all _ fun x => (hsec x).1, ?_⟩
    exact (integrable_grad_mul h hum hr2 y j).norm.congr (ae_of_all _ fun x => (hnorm x).symm)
  have hinner : (fun s => ∫ x, H s x) =ᵐ[mixLaw r] fun s => ∫ x, bump q s (x - y) * du x j := by
    have hpos : ∀ᵐ s ∂(mixLaw r), 0 < s := by
      have h0 : ∀ᵐ τ ∂(ProbabilityTheory.gammaMeasure 5 1), 0 < 2 * r * √τ := by
        filter_upwards [ae_pos_gamma_five] with τ hτ
        have := Real.sqrt_pos.2 hτ
        positivity
      exact (ae_map_iff (measurable_mixMap r).aemeasurable measurableSet_Ioi).2 h0
    filter_upwards [hpos] with s hs
    have hφ : ContDiff ℝ 1 fun x => bump q s (x - y) :=
      ((contDiff_bump q s).of_le one_le_two).comp (contDiff_id.sub contDiff_const)
    have hφc : HasCompactSupport fun x => bump q s (x - y) := by
      have := (hasCompactSupport_bump h hs).comp_homeomorph (Homeomorph.subRight y)
      exact this
    have hfd (x : Vec 2) : fderiv ℝ (fun x => bump q s (x - y)) x (Pi.single j 1) =
        bumpWeight q (y - x) s * invSq q (y - x) j := by
      rw [fderiv_comp_sub]
      change grad (bump q s) (x - y) j = _
      have e1 : invSq q (x - y) j = -invSq q (y - x) j := by
        simp only [invSq, matVecMul, Fin.sum_univ_two, Pi.sub_apply]
        ring
      have e2 : bumpWeight q (x - y) s = bumpWeight q (y - x) s := by
        unfold bumpWeight
        rw [← gaugeSq_neg q (y - x), neg_sub]
      rw [grad_bump_eq h, e1, e2]
      ring
    have := integral_mul_fderiv_of_contDiff_one hu hφ hφc j
    simp only [hfd] at this
    simp only [hH, mul_neg, integral_neg]
    rw [this, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  refine ⟨hint.integral_prod_left.congr hinner, ?_⟩
  rw [← integral_congr_ae hinner, integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun x => (hsec x).2.symm)

end HDHC.Plane.P7
