import HDHCPlane.Statements.Kernel.GaussMixture
import HDHCPlane.Proofs.Kernel.GaussMixture.Formula

/-!
# Lemma `l:kernel` (ii): proof of `GaussMixture.Stmt`
-/

open MeasureTheory ProbabilityTheory Set

namespace HDHC.Plane

namespace P7

theorem mixLaw_Iic_zero {r : ℝ} (hr : 0 < r) : mixLaw r (Iic 0) = 0 := by
  rw [mixLaw, Measure.map_apply (measurable_mixMap r) measurableSet_Iic]
  have h : ∀ᵐ τ ∂(gammaMeasure 5 1), τ ∉ (fun τ : ℝ => 2 * r * √τ) ⁻¹' Iic 0 := by
    filter_upwards [ae_pos_gamma_five] with τ hτ
    have : 0 < 2 * r * √τ := by have := Real.sqrt_pos.2 hτ; positivity
    simpa using this
  exact measure_eq_zero_iff_ae_notMem.2 h

theorem rpow_div_mix {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (i : ℝ) :
    (r / (2 * r * √τ)) ^ i = (2⁻¹ : ℝ) ^ i * τ ^ (-(i / 2)) := by
  have e : r / (2 * r * √τ) = 2⁻¹ * (√τ)⁻¹ := by
    have := hr.ne'
    have := (Real.sqrt_pos.2 hτ).ne'
    field_simp
  rw [e, Real.mul_rpow (by norm_num) (inv_nonneg.2 (Real.sqrt_nonneg _)),
    Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le, ← Real.rpow_mul hτ.le]
  ring_nf

/-- The negative moments `∫ (r / s)^i μ_r(ds)`, `0 ≤ i ≤ 3`. -/
theorem mixLaw_neg_moment :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ i : ℝ, 0 ≤ i → i ≤ 3 →
      Integrable (fun s => (r / s) ^ i) (mixLaw r) ∧ ∫ s, (r / s) ^ i ∂(mixLaw r) ≤ C := by
  have h32 := gamma_five_rpow (a := -(3 / 2)) (by norm_num)
  have hM : Integrable (fun τ : ℝ => 1 + τ ^ (-(3 / 2) : ℝ)) (gammaMeasure 5 1) :=
    (integrable_const 1).add h32.1
  refine ⟨∫ τ, 1 + τ ^ (-(3 / 2) : ℝ) ∂(gammaMeasure 5 1), fun r hr i hi hi3 => ?_⟩
  have hF : Measurable fun s : ℝ => (r / s) ^ i := by fun_prop
  have hle : ∀ᵐ τ ∂(gammaMeasure 5 1),
      (r / (2 * r * √τ)) ^ i ≤ 1 + τ ^ (-(3 / 2) : ℝ) := by
    filter_upwards [ae_pos_gamma_five] with τ hτ
    rw [rpow_div_mix hr hτ]
    have h1 : (2⁻¹ : ℝ) ^ i ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hi
    have h2 : τ ^ (-(i / 2)) ≤ 1 + τ ^ (-(3 / 2) : ℝ) := by
      rcases le_total τ 1 with h | h
      · have := Real.rpow_le_rpow_of_exponent_ge hτ h (show -(3 / 2) ≤ -(i / 2) by linarith)
        linarith
      · have := Real.rpow_le_one_of_one_le_of_nonpos h (show -(i / 2) ≤ 0 by linarith)
        have := Real.rpow_nonneg hτ.le (-(3 / 2))
        linarith
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hτ.le _) h1).trans h2
  have hnn : ∀ᵐ τ ∂(gammaMeasure 5 1), 0 ≤ (r / (2 * r * √τ)) ^ i :=
    ae_of_all _ fun τ => Real.rpow_nonneg (by positivity) _
  have hint : Integrable (fun τ => (r / (2 * r * √τ)) ^ i) (gammaMeasure 5 1) := by
    refine hM.mono' (hF.comp (measurable_mixMap r)).aestronglyMeasurable ?_
    filter_upwards [hle, hnn] with τ h h0
    rwa [Real.norm_of_nonneg h0]
  rw [integrable_mixLaw_iff r hF, integral_mixLaw r hF]
  exact ⟨hint, integral_mono_ae hint hM hle⟩

/-- The tails, `μ_r((ϱ, ∞)) ≤ C_N (r/ϱ)^N`. -/
theorem mixLaw_tail (N : ℕ) :
    ∃ C : ℝ, ∀ r ϱ : ℝ, 0 < r → 0 < ϱ →
      (mixLaw r).real (Ioi ϱ) ≤ C * (r / ϱ) ^ N := by
  have hN := gamma_five_rpow (a := (N : ℝ) / 2)
    (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  refine ⟨2 ^ N * ∫ τ, τ ^ ((N : ℝ) / 2) ∂(gammaMeasure 5 1), fun r ϱ hr hϱ => ?_⟩
  set F : ℝ → ℝ := fun s => (|s| / ϱ) ^ N with hFdef
  have hF : Measurable F := by fun_prop
  have e : ∀ᵐ τ ∂(gammaMeasure 5 1),
      F (2 * r * √τ) = (2 * (r / ϱ)) ^ N * τ ^ ((N : ℝ) / 2) := by
    filter_upwards [ae_pos_gamma_five] with τ hτ
    have h1 : τ ^ ((N : ℝ) / 2) = √τ ^ N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
      ring_nf
    have h2 : |2 * r * √τ| = 2 * r * √τ := abs_of_nonneg (by positivity)
    rw [h1, hFdef]
    dsimp only
    rw [h2, ← mul_pow]
    ring
  have hint : Integrable F (mixLaw r) := by
    rw [integrable_mixLaw_iff r hF]
    exact (hN.1.const_mul _).congr (e.mono fun _ h => h.symm)
  have hle (s : ℝ) : (Ioi ϱ).indicator 1 s ≤ F s := by
    refine indicator_apply_le' (fun hs => ?_) fun _ => by positivity
    refine one_le_pow₀ ((one_le_div hϱ).2 ?_)
    exact (le_of_lt hs).trans (le_abs_self s)
  rw [← integral_indicator_one measurableSet_Ioi]
  refine (integral_mono ((integrable_const 1).indicator measurableSet_Ioi) hint hle).trans
    (le_of_eq ?_)
  rw [integral_mixLaw r hF, integral_congr_ae e, integral_const_mul, mul_pow]
  ring

end P7

open P7 in
/-- `l:kernel` (ii). -/
theorem GaussMixture.proof : GaussMixture.Stmt :=
  ⟨fun r hr => ⟨isProbabilityMeasure_mixLaw r, mixLaw_Iic_zero hr⟩,
    fun _ _ h _ hr x => integral_bump_mixLaw (det_pos' h) hr x, mixLaw_tail, mixLaw_neg_moment⟩

end HDHC.Plane
