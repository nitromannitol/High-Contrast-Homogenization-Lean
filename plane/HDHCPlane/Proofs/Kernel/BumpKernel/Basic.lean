import HDHCPlane.Proofs.Kernel.GaussMixture.Formula
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The bumps `β_r`: smoothness, gradient and mass

Helpers for `BumpKernel.Stmt` and for `HeatPotential.Stmt` (ii). The mass is obtained from the
mixture formula: `∫ β_s` does not depend on `s` by scaling, and `g_1 = ∫ β_s μ_1(ds)` has integral
one.
-/

open MeasureTheory Matrix Set

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ r : ℝ}

/-- The derivative of `t ↦ t₊^{n+2}`. -/
theorem hasDerivAt_posPow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => max 0 τ ^ (n + 2)) ((n + 2) * max 0 t ^ (n + 1)) t := by
  have neg : ∀ x ∈ Iic (0 : ℝ), max 0 x ^ (n + 2) = 0 := fun x hx => by
    rw [max_eq_left (mem_Iic.1 hx), zero_pow (by omega)]
  have pos : ∀ x ∈ Ici (0 : ℝ), max 0 x ^ (n + 2) = x ^ (n + 2) := fun x hx => by
    rw [max_eq_right (mem_Ici.1 hx)]
  have dpow (x : ℝ) : HasDerivAt (fun τ : ℝ => τ ^ (n + 2)) ((n + 2) * x ^ (n + 1)) x := by
    simpa using hasDerivAt_pow (n + 2) x
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_left h.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact neg x (Iio_subset_Iic_self hx)
  · rw [max_self, zero_pow (by omega), mul_zero]
    have h1 : HasDerivWithinAt (fun τ : ℝ => max 0 τ ^ (n + 2)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr neg (neg 0 self_mem_Iic)
    have h2 : HasDerivWithinAt (fun τ : ℝ => max 0 τ ^ (n + 2)) 0 (Ici 0) 0 := by
      have := (dpow 0).hasDerivWithinAt (s := Ici 0)
      rw [zero_pow (by omega), mul_zero] at this
      exact this.congr pos (pos 0 self_mem_Ici)
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [max_eq_right h.le]
    refine (dpow t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact pos x (Ioi_subset_Ici_self hx)

theorem contDiff_posPow_three : ContDiff ℝ 2 fun τ : ℝ => max 0 τ ^ 3 := by
  have d1 : deriv (fun τ : ℝ => max 0 τ ^ 3) = fun τ => 3 * max 0 τ ^ 2 := by
    funext t
    rw [(hasDerivAt_posPow 1 t).deriv]
    norm_num
  have d2 : deriv (fun τ : ℝ => 3 * max 0 τ ^ 2) = fun τ => 6 * max 0 τ := by
    funext t
    rw [((hasDerivAt_posPow 0 t).const_mul 3).deriv]
    norm_num
    ring
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_posPow 1 t).differentiableAt, by simp, ?_⟩
  rw [d1, contDiff_one_iff_deriv]
  refine ⟨fun t => ((hasDerivAt_posPow 0 t).const_mul 3).differentiableAt, ?_⟩
  rw [d2]
  fun_prop

theorem contDiff_bump (q : Mat 2) (r : ℝ) : ContDiff ℝ 2 (bump q r) := by
  have h : ContDiff ℝ 2 fun x => 1 - gaugeSq q x / r ^ 2 :=
    contDiff_const.sub ((contDiff_gaugeSq q (n := 2)).div_const _)
  exact contDiff_const.mul (contDiff_posPow_three.comp h)

theorem bump_nonneg (h : IsShape q Λ) (r : ℝ) (x : Vec 2) : 0 ≤ bump q r x := by
  have := det_pos' h
  unfold bump
  exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) (pow_nonneg (le_max_left _ _) _)

theorem bump_neg (q : Mat 2) (r : ℝ) (x : Vec 2) : bump q r (-x) = bump q r x := by
  simp only [bump, gaugeSq_neg]

theorem bump_eq_zero (hr : 0 < r) {x : Vec 2} (hx : r ^ 2 ≤ gaugeSq q x) : bump q r x = 0 := by
  have : 1 - gaugeSq q x / r ^ 2 ≤ 0 := by
    rw [sub_nonpos, one_le_div (by positivity)]
    exact hx
  rw [bump, max_eq_left this, zero_pow (by norm_num), mul_zero]

theorem hasCompactSupport_bump (h : IsShape q Λ) (hr : 0 < r) : HasCompactSupport (bump q r) := by
  have hΛ : 0 ≤ Λ := le_trans zero_le_one (one_le_lambda h)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec 2) (Λ * r)) fun x hx => ?_
  refine bump_eq_zero hr (le_of_not_gt fun hlt => hx ?_)
  rw [mem_closedBall_zero_iff]
  have h1 : ‖x‖ ^ 2 ≤ (Λ * r) ^ 2 := by
    rw [mul_pow]
    exact (norm_sq_le_gaugeSq h x).trans (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΛ hr.le)).1 h1

theorem integrable_bump (h : IsShape q Λ) (hr : 0 < r) : Integrable (bump q r) :=
  (contDiff_bump q r).continuous.integrable_of_hasCompactSupport (hasCompactSupport_bump h hr)

theorem bump_scale (q : Mat 2) (hr : r ≠ 0) (x : Vec 2) :
    bump q r x = (r ^ 2)⁻¹ * bump q 1 (r⁻¹ • x) := by
  have e : gaugeSq q (r⁻¹ • x) = gaugeSq q x / r ^ 2 := by
    simp only [gaugeSq, vecNormSq_two, matVecMul, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    field_simp
  unfold bump
  rw [e, one_pow, div_one, mul_one]
  have := Real.pi_ne_zero
  field_simp

theorem integral_bump_eq_one_scale (q : Mat 2) (hr : 0 < r) :
    ∫ x, bump q r x = ∫ x, bump q 1 x := by
  simp_rw [bump_scale q hr.ne']
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume (fun x => bump q 1 x) r,
    Module.finrank_fin_fun, abs_of_pos (pow_pos hr 2), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- `∫ β_r = 1`. -/
theorem integral_bump (h : IsShape q Λ) (hr : 0 < r) : ∫ x, bump q r x = 1 := by
  rw [integral_bump_eq_one_scale q hr]
  have hd := det_pos' h
  have hpos : ∀ᵐ s ∂(mixLaw 1), 0 < s := by
    have h0 : ∀ᵐ τ ∂(ProbabilityTheory.gammaMeasure 5 1), 0 < 2 * 1 * √τ := by
      filter_upwards [ae_pos_gamma_five] with τ hτ
      have := Real.sqrt_pos.2 hτ
      positivity
    exact (ae_map_iff (measurable_mixMap 1).aemeasurable measurableSet_Ioi).2 h0
  have hm : Measurable fun p : ℝ × Vec 2 => bump q p.1 p.2 := by
    have := (continuous_gaugeSq q).measurable
    unfold bump
    fun_prop
  have hint : Integrable (fun p : ℝ × Vec 2 => bump q p.1 p.2) ((mixLaw 1).prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hpos.mono fun s hs => integrable_bump h hs, ?_⟩
    refine (integrable_const (∫ x, bump q 1 x)).congr (hpos.mono fun s hs => ?_)
    simp_rw [Real.norm_of_nonneg (bump_nonneg h _ _)]
    exact (integral_bump_eq_one_scale q hs).symm
  have h1 : ∫ x, (∫ s, bump q s x ∂(mixLaw 1)) = 1 := by
    simp_rw [(integral_bump_mixLaw hd one_pos _).2]
    exact integral_gauss h (by norm_num)
  have h2 : ∫ s, (∫ x, bump q s x) ∂(mixLaw 1) = ∫ x, bump q 1 x := by
    have e : (fun s => ∫ x, bump q s x) =ᵐ[mixLaw 1] fun _ => ∫ x, bump q 1 x :=
      hpos.mono fun s hs => integral_bump_eq_one_scale q hs
    rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
  rw [← h2, integral_integral_swap hint, h1]

/-! ## The gradient -/

theorem hasFDerivAt_bump (h : IsShape q Λ) (r : ℝ) (x : Vec 2) :
    HasFDerivAt (bump q r)
      ((-(24 / (Real.pi * r ^ 4 * q.det) * max 0 (1 - gaugeSq q x / r ^ 2) ^ 2 * invSq q x 0)) •
          (ContinuousLinearMap.proj 0 : Vec 2 →L[ℝ] ℝ) +
        (-(24 / (Real.pi * r ^ 4 * q.det) * max 0 (1 - gaugeSq q x / r ^ 2) ^ 2 * invSq q x 1)) •
          ContinuousLinearMap.proj 1) x := by
  have h1 := ((hasFDerivAt_gaugeSq h x).mul_const (r ^ 2)⁻¹).const_sub 1
  have h2 := (hasDerivAt_posPow 1 (1 - gaugeSq q x * (r ^ 2)⁻¹)).comp_hasFDerivAt x h1
  have h3 := h2.const_mul (4 / (Real.pi * r ^ 2 * q.det))
  have e : bump q r = fun y => 4 / (Real.pi * r ^ 2 * q.det) *
      max 0 (1 - gaugeSq q y * (r ^ 2)⁻¹) ^ (1 + 2) := by
    funext y
    rw [bump, div_eq_mul_inv (gaugeSq q y)]
  rw [e]
  refine h3.congr_fderiv ?_
  rw [div_eq_mul_inv (gaugeSq q x) (r ^ 2)]
  ext v
  simp
  ring

theorem grad_bump (h : IsShape q Λ) (r : ℝ) (x : Vec 2) (j : Fin 2) :
    grad (bump q r) x j =
      -(24 / (Real.pi * r ^ 4 * q.det) * max 0 (1 - gaugeSq q x / r ^ 2) ^ 2 * invSq q x j) := by
  rw [grad, (hasFDerivAt_bump h r x).fderiv]
  fin_cases j <;> simp

theorem vecNormSq_invSq_le (h : IsShape q Λ) (x : Vec 2) :
    vecNormSq (invSq q x) ≤ gaugeSq q x := by
  have e : invSq q x = matVecMul q⁻¹ (matVecMul q⁻¹ x) := by
    change (q⁻¹ * q⁻¹) *ᵥ x = q⁻¹ *ᵥ (q⁻¹ *ᵥ x)
    rw [mulVec_mulVec]
  rw [e]
  exact gaugeSq_le h (matVecMul q⁻¹ x)

/-- `|∇β_r|² ≤ (24 / (π r⁴ det 𝐪))² (1 - γ/r²)₊⁴ γ`. -/
theorem vecNormSq_grad_bump_le (h : IsShape q Λ) (r : ℝ) (x : Vec 2) :
    vecNormSq (grad (bump q r) x) ≤
      (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * max 0 (1 - gaugeSq q x / r ^ 2) ^ 4 *
        gaugeSq q x := by
  set c := 24 / (Real.pi * r ^ 4 * q.det) * max 0 (1 - gaugeSq q x / r ^ 2) ^ 2 with hc
  have e : vecNormSq (grad (bump q r) x) = c ^ 2 * vecNormSq (invSq q x) := by
    simp only [vecNormSq_two, grad_bump h, ← hc]
    ring
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left (vecNormSq_invSq_le h x) (sq_nonneg c)) (le_of_eq ?_)
  rw [hc]
  ring

end HDHC.Plane.P7
