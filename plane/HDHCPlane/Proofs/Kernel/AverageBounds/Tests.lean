import HDHCPlane.Proofs.Kernel.Growth.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `C¹` functions of compact support as test functions

Helpers for Lemma `l:avg` (iii): the bumps `β_s` are `C²` with compact support, so they lie in
`H¹(ℝ²)` and in `H¹₀` of every bounded open set that contains their support.
-/

open MeasureTheory Filter
open scoped Topology ContDiff Convolution ENNReal

namespace HDHC.Plane.P8

variable {g : Vec 2 → ℝ}

theorem continuous_grad_of_contDiff (hg : ContDiff ℝ 1 g) : Continuous (grad g) :=
  continuous_pi fun _ => (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_grad (hc : HasCompactSupport g) : HasCompactSupport (grad g) :=
  HasCompactSupport.intro hc fun x hx => by
    funext i
    simp [grad, fderiv_of_notMem_tsupport ℝ hx]

/-- A `C¹` function of compact support is in `H¹_loc(ℝ²)`. -/
theorem isH1Loc_of_contDiff_one (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    IsH1Loc Set.univ g (grad g) := by
  have h2 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc
  have h3 : MemLp (grad g) 2 volume :=
    (continuous_grad_of_contDiff hg).memLp_of_hasCompactSupport (hasCompactSupport_grad hc)
  refine ⟨fun K _ _ => h2.restrict K, fun K _ _ => h3.restrict K, fun i φ h1 h4 _ => ?_⟩
  have hφ' : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg' : Continuous fun x => (fderiv ℝ g x) (Pi.single i 1) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun x => (fderiv ℝ g x) (Pi.single i 1) * φ x :=
    (hg'.mul h1.continuous).integrable_of_hasCompactSupport h4.mul_left
  have i2 : Integrable fun x => g x * (fderiv ℝ φ x) (Pi.single i 1) :=
    (hg.continuous.mul hφ').integrable_of_hasCompactSupport hc.mul_right
  have i3 : Integrable fun x => g x * φ x :=
    (hg.continuous.mul h1.continuous).integrable_of_hasCompactSupport hc.mul_right
  rw [Measure.restrict_univ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
    (fun x _ => hg.differentiable one_ne_zero x)
    (fun x _ => h1.differentiable (by simp) x)

/-- A `C¹` function of compact support as an element of `H¹(ℝ²)`. -/
noncomputable def h1OfContDiff (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    H1Function (Set.univ : Set (Vec 2)) where
  toFun := g
  grad := grad g
  memL2 := by
    rw [Measure.restrict_univ]
    exact hg.continuous.memLp_of_hasCompactSupport hc
  gradMemL2 i := by
    rw [Measure.restrict_univ]
    exact ((continuous_grad_of_contDiff hg).memLp_of_hasCompactSupport
      (hasCompactSupport_grad hc)).eval i
  hasWeakGradient := (isH1Loc_of_contDiff_one hg hc).hasWeakGradient

/-- Mollifications of a continuous function of compact support converge in `L²` of every set of
finite measure. -/
private theorem tendsto_eLpNorm_mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Vec 2 → E} (hf : Continuous f) (hc : HasCompactSupport f)
    {b : ℕ → ContDiffBump (0 : Vec 2)} (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {U : Set (Vec 2)} (hU : volume U ≠ ⊤) :
    Tendsto (fun n => eLpNorm
      (fun x => ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) 2
      (volume.restrict U)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.lt_top⟩
  have huc : UniformContinuous f := hc.uniformContinuous_of_continuous hf
  set A : ℝ≥0∞ := (volume.restrict U) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ with hA
  have hA' : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, eLpNorm
      (fun x => ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) 2
      (volume.restrict U) ≤ A * ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 huc ε hε
    filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
    refine eLpNorm_le_of_ae_bound ?_ (ae_of_all _ fun x => ?_)
    · have : Continuous ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
        (b n).hasCompactSupport_normed.continuous_convolution_left _
          (b n).continuous_normed hf.locallyIntegrable
      exact (this.sub hf).aestronglyMeasurable
    · rw [← dist_eq_norm]
      refine (b n).dist_normed_convolution_le hf.aestronglyMeasurable fun y hy => ?_
      exact (h (lt_trans (Metric.mem_ball.1 hy) hn)).le
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h1 : Tendsto (fun t : ℝ => A * ENNReal.ofReal t) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
      (a := A) (Or.inr hA')
    simpa using this
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), A * ENNReal.ofReal t ≤ ε :=
    ((h1.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
  exact (key t ht0).mono fun n hn => hn.trans ht

/-- A `C¹` function with compact support in a bounded open set `U` is in `H¹₀(U)`. -/
theorem exists_H10_of_contDiff_one {U : Set (Vec 2)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ U) : ∃ u : H10Function U, u.toFun = g ∧ u.grad = grad g := by
  set b : ℕ → ContDiffBump (0 : Vec 2) := fun n =>
    ⟨1 / (n + 2), 1 / (n + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩ with hb
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨δ, hδ, hsub⟩ := hc.isCompact.exists_cthickening_subset_open hUo hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hδ))
  set ψ : ℕ → Vec 2 → ℝ := fun n =>
    (b (n + N)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hψ
  have hsm (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    (b (n + N)).hasCompactSupport_normed.contDiff_convolution_left _ (b (n + N)).contDiff_normed
      hg.continuous.locallyIntegrable
  have hcs (n : ℕ) : HasCompactSupport (ψ n) :=
    (b (n + N)).hasCompactSupport_normed.convolution _ hc
  have hts (n : ℕ) : tsupport (ψ n) ⊆ U := by
    refine Set.Subset.trans ?_ hsub
    refine closure_minimal ?_ Metric.isClosed_cthickening
    intro x hx
    have h1 := MeasureTheory.support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) (f := (b (n + N)).normed volume) (g := g) hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 h1
    rw [(b (n + N)).support_normed_eq] at hu
    refine Metric.mem_cthickening_of_dist_le _ v δ _ (subset_tsupport _ hv) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (le_of_lt (mem_ball_zero_iff.1 hu)).trans (hN _ (Nat.le_add_left N n)).le
  have hder (i : Fin 2) (n : ℕ) (x : Vec 2) : fderiv ℝ (ψ n) x (Pi.single i 1) =
      ((b (n + N)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun z => grad g z i) x := by
    have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (((b (n + N)).continuous_normed (μ := volume)).locallyIntegrable) hg x
    rw [(h1 : HasFDerivAt (ψ n) _ x).fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (((b (n + N)).continuous_normed (μ := volume)).locallyIntegrable) (hc.fderiv ℝ)
      (hg.continuous_fderiv one_ne_zero) x (Pi.single i 1)
  have hr' : Tendsto (fun n => (b (n + N)).rOut) atTop (𝓝 0) := hr.comp (tendsto_add_atTop_nat N)
  have hUv : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hH := toH1 hUb (isH1Loc_of_contDiff_one hg hc)
  refine ⟨{ toH1Function := toH1 hUb (isH1Loc_of_contDiff_one hg hc)
            approx := ψ
            approx_smooth := hsm
            approx_hasCompactSupport := hcs
            approx_support_subset := hts
            tendsto_approx := tendsto_eLpNorm_mollify hg.continuous hc hr' hUv
            tendsto_approx_grad := fun i => ?_ }, rfl, rfl⟩
  have hgi : Continuous fun z => grad g z i :=
    (continuous_apply i).comp (continuous_grad_of_contDiff hg)
  have hci : HasCompactSupport fun z => grad g z i :=
    (hasCompactSupport_grad hc).comp_left (g := fun v : Vec 2 => v i) rfl
  refine (tendsto_eLpNorm_mollify hgi hci hr' hUv).congr fun n => ?_
  refine congrArg (fun F => eLpNorm F 2 (volume.restrict U)) (funext fun x => ?_)
  rw [hder]
  rfl

end HDHC.Plane.P8
