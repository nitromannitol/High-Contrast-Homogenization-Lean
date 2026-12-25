import HDHCPlane.Proofs.Kernel.GaussKernel.Basic
import HDHCPlane.Proofs.Kernel.MixMoment

/-!
# The mixture integrals

Helpers for `GaussMixture.Stmt` and for the differentiated mixture formula used in
`HeatPotential.Stmt` (ii): `∫_0^∞ (τ - u)₊ⁿ e^{-τ} dτ = n! e^{-u}`, and the integral against `μ_r`
of `c s^{-2 (k + 1)} (1 - γ / s²)₊ⁿ`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Nat

namespace HDHC.Plane.P7

theorem integral_posPow_mul_exp {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun τ => max 0 (τ - u) ^ n * Real.exp (-τ)) (Ioi 0) ∧
      ∫ τ in Ioi 0, max 0 (τ - u) ^ n * Real.exp (-τ) = Real.exp (-u) * n ! := by
  set h : ℝ → ℝ := (Ioi 0).indicator fun σ => Real.exp (-σ) * σ ^ (((n : ℝ) + 1) - 1) with hh
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow (σ : ℝ) : σ ^ (((n : ℝ) + 1) - 1) = σ ^ n := by
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hint : Integrable h :=
    (integrable_indicator_iff measurableSet_Ioi).2 (Real.GammaIntegral_convergent hn1)
  have hI : ∫ σ, h σ = n ! := by
    rw [hh, integral_indicator measurableSet_Ioi, ← Real.Gamma_eq_integral hn1,
      Real.Gamma_nat_eq_factorial]
  have e : (Ioi 0).indicator (fun τ => max 0 (τ - u) ^ n * Real.exp (-τ)) =
      fun τ => Real.exp (-u) * h (τ - u) := by
    funext τ
    by_cases hτ : u < τ
    · have h0 : 0 < τ := lt_of_le_of_lt hu hτ
      rw [indicator_of_mem (mem_Ioi.2 h0), hh, indicator_of_mem (mem_Ioi.2 (sub_pos.2 hτ))]
      simp only [hpow]
      rw [max_eq_right (sub_nonneg.2 hτ.le), ← mul_assoc, ← Real.exp_add]
      ring_nf
    · have h1 : h (τ - u) = 0 := indicator_of_notMem (by simpa using not_lt.1 hτ) _
      rw [h1, mul_zero]
      refine indicator_apply_eq_zero.2 fun _ => ?_
      rw [max_eq_left (sub_nonpos.2 (not_lt.1 hτ)), zero_pow hn, zero_mul]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, e]
    exact (hint.comp_sub_right u).const_mul _
  · rw [← integral_indicator measurableSet_Ioi, e, integral_const_mul,
      integral_sub_right_eq_self h u, hI]

/-- If `F (2 r √τ) τ⁴ e^{-τ} / 24 = c (τ - u)₊ⁿ e^{-τ}` on `τ > 0`, then
`∫ F dμ_r = c n! e^{-u}`. -/
theorem integral_mixLaw_eq {r u c : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : n ≠ 0) {F : ℝ → ℝ}
    (hF : Measurable F)
    (h : ∀ τ : ℝ, 0 < τ → τ ^ 4 * Real.exp (-τ) / 24 * F (2 * r * √τ) =
      c * (max 0 (τ - u) ^ n * Real.exp (-τ))) :
    Integrable F (mixLaw r) ∧ ∫ s, F s ∂(mixLaw r) = c * (Real.exp (-u) * n !) := by
  have hI := integral_posPow_mul_exp hu hn
  constructor
  · rw [integrable_mixLaw_iff r hF, integrable_gamma_five_iff]
    exact IntegrableOn.congr_fun (hI.1.const_mul c) (fun τ hτ => (h τ hτ).symm) measurableSet_Ioi
  · rw [integral_mixLaw r hF, integral_gamma_five,
      setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => h τ hτ), integral_const_mul, hI.2]

theorem max_one_sub_div_mul {u τ : ℝ} (hτ : 0 < τ) : max 0 (1 - u / τ) * τ = max 0 (τ - u) := by
  rw [max_mul_of_nonneg _ _ hτ.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hτ.ne']

theorem measurable_bump (q : Mat 2) (x : Vec 2) : Measurable fun s => bump q s x := by
  unfold bump
  fun_prop

/-- `g_{r²}(x) = ∫ β_s(x) μ_r(ds)`. -/
theorem integral_bump_mixLaw {q : Mat 2} (hd : 0 < q.det) {r : ℝ} (hr : 0 < r) (x : Vec 2) :
    Integrable (fun s => bump q s x) (mixLaw r) ∧
      ∫ s, bump q s x ∂(mixLaw r) = gauss q (r ^ 2) x := by
  set u := gaugeSq q x / (4 * r ^ 2) with hu
  have hu0 : 0 ≤ u := div_nonneg (gaugeSq_nonneg _ _) (by positivity)
  have key : ∀ τ : ℝ, 0 < τ → τ ^ 4 * Real.exp (-τ) / 24 * bump q (2 * r * √τ) x =
      (24 * Real.pi * r ^ 2 * q.det)⁻¹ * (max 0 (τ - u) ^ 3 * Real.exp (-τ)) := by
    intro τ hτ
    have hs : (2 * r * √τ) ^ 2 = 4 * r ^ 2 * τ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
    have h1 : gaugeSq q x / (4 * r ^ 2 * τ) = u / τ := by rw [hu, div_div]
    unfold bump
    rw [hs, h1, ← max_one_sub_div_mul (u := u) hτ]
    have := Real.pi_ne_zero
    have := hr.ne'
    have := hτ.ne'
    have := hd.ne'
    field_simp
  have := integral_mixLaw_eq hu0 (n := 3) (by norm_num) (measurable_bump q x) key
  refine ⟨this.1, this.2.trans ?_⟩
  have h6 : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have he : Real.exp (-u) = Real.exp (-gaugeSq q x / (4 * r ^ 2)) := by rw [hu, neg_div]
  rw [h6, he, gauss]
  have := Real.pi_ne_zero
  have := hr.ne'
  have := hd.ne'
  field_simp
  ring

end HDHC.Plane.P7
