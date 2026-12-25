import HDHCPlane.Proofs.Kernel.GaussKernel.Shape
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Gaussian kernels: formulas, mass and semigroup

Helpers for `GaussKernel.Stmt`. Positivity, the integral of `g_t`, its derivatives in `x` and `t`,
the heat equation and `g_t * g_{t'} = g_{t + t'}`.
-/

open MeasureTheory Matrix

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ t : ℝ}

/-- `𝐪⁻² x`. -/
noncomputable def invSq (q : Mat 2) (x : Vec 2) : Vec 2 := matVecMul (q⁻¹ * q⁻¹) x

theorem gauss_pos (h : IsShape q Λ) (ht : 0 < t) (x : Vec 2) : 0 < gauss q t x := by
  have := det_pos' h
  exact mul_pos (inv_pos.2 (by positivity)) (Real.exp_pos _)

theorem gauss_nonneg (h : IsShape q Λ) (ht : 0 < t) (x : Vec 2) : 0 ≤ gauss q t x :=
  (gauss_pos h ht x).le

theorem contDiff_gauss (q : Mat 2) (t : ℝ) {n : ℕ∞} : ContDiff ℝ n (gauss q t) := by
  unfold gauss
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_gaugeSq q).neg.div_const _))

theorem continuous_gauss (q : Mat 2) (t : ℝ) : Continuous (gauss q t) :=
  (contDiff_gauss q t (n := 0)).continuous

theorem gauss_neg (q : Mat 2) (t : ℝ) (x : Vec 2) : gauss q t (-x) = gauss q t x := by
  simp only [gauss, gaugeSq_neg]

/-- The isotropic kernel is integrable, with integral `4 π t`. -/
theorem integrable_exp_vecNormSq (ht : 0 < t) :
    Integrable (fun u : Vec 2 => Real.exp (-(vecNormSq u) / (4 * t))) ∧
      ∫ u : Vec 2, Real.exp (-(vecNormSq u) / (4 * t)) = 4 * Real.pi * t := by
  have e : (fun u : Vec 2 => Real.exp (-(vecNormSq u) / (4 * t))) =
      fun u => ∏ i : Fin 2, Real.exp (-(1 / (4 * t)) * u i ^ 2) := by
    funext u
    rw [Fin.prod_univ_two, ← Real.exp_add, vecNormSq_two]
    congr 1
    ring
  have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
  rw [e]
  refine ⟨Integrable.fintype_prod (f := fun _ : Fin 2 => fun a : ℝ =>
    Real.exp (-(1 / (4 * t)) * a ^ 2)) fun _ => integrable_exp_neg_mul_sq hb, ?_⟩
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin 2)
    (fun a : ℝ => Real.exp (-(1 / (4 * t)) * a ^ 2)), integral_gaussian, Fintype.card_fin,
    Real.sq_sqrt (by positivity)]
  field_simp

theorem integrable_gauss (h : IsShape q Λ) (ht : 0 < t) : Integrable (gauss q t) := by
  unfold gauss
  exact (integrable_comp_inv h (integrable_exp_vecNormSq ht).1).const_mul _

theorem integral_gauss (h : IsShape q Λ) (ht : 0 < t) : ∫ x, gauss q t x = 1 := by
  have hd := det_pos' h
  unfold gauss gaugeSq
  rw [integral_const_mul,
    integral_comp_inv h (fun u => Real.exp (-(vecNormSq u) / (4 * t))),
    (integrable_exp_vecNormSq ht).2, smul_eq_mul]
  field_simp

theorem gauss_mul_gauss (h : IsShape q Λ) {t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (x z : Vec 2) :
    gauss q t' (x - z) * gauss q t z =
      gauss q (t + t') x * gauss q (t * t' / (t + t')) (z - (t / (t + t')) • x) := by
  have hd := (det_pos' h).ne'
  have hs : 0 < t + t' := add_pos ht ht'
  have key : gaugeSq q (x - z) / (4 * t') + gaugeSq q z / (4 * t) =
      gaugeSq q x / (4 * (t + t')) +
        gaugeSq q (z - (t / (t + t')) • x) / (4 * (t * t' / (t + t'))) := by
    simp only [gaugeSq, vecNormSq_two, matVecMul, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  unfold gauss
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
  congr 1
  · have := Real.pi_ne_zero
    have := ht.ne'
    have := ht'.ne'
    have := hs.ne'
    field_simp
  · congr 1
    have e1 := neg_div (4 * t') (gaugeSq q (x - z))
    have e2 := neg_div (4 * t) (gaugeSq q z)
    have e3 := neg_div (4 * (t + t')) (gaugeSq q x)
    have e4 := neg_div (4 * (t * t' / (t + t'))) (gaugeSq q (z - (t / (t + t')) • x))
    linarith

/-- `g_t * g_{t'} = g_{t + t'}`. -/
theorem integral_gauss_conv (h : IsShape q Λ) {t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (x : Vec 2) :
    ∫ z, gauss q t' (x - z) * gauss q t z = gauss q (t + t') x := by
  have hs : 0 < t * t' / (t + t') := div_pos (mul_pos ht ht') (add_pos ht ht')
  simp_rw [gauss_mul_gauss h ht ht' x]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z => gauss q (t * t' / (t + t')) z),
    integral_gauss h hs, mul_one]

/-! ## Derivatives -/

theorem isSymm_invSq (h : IsShape q Λ) (i j : Fin 2) : (q⁻¹ * q⁻¹) i j = (q⁻¹ * q⁻¹) j i := by
  have hT : (q⁻¹)ᵀ = q⁻¹ := by rw [transpose_nonsing_inv, h.isSymm]
  have : (q⁻¹ * q⁻¹)ᵀ = q⁻¹ * q⁻¹ := by rw [transpose_mul, hT]
  conv_lhs => rw [← this]
  rfl

theorem gaugeSq_eq_invSq (h : IsShape q Λ) (x : Vec 2) :
    gaugeSq q x = x 0 * invSq q x 0 + x 1 * invSq q x 1 := by
  have hT : (q⁻¹)ᵀ = q⁻¹ := by rw [transpose_nonsing_inv, h.isSymm]
  have : (q⁻¹ *ᵥ x) ⬝ᵥ (q⁻¹ *ᵥ x) = x ⬝ᵥ ((q⁻¹ * q⁻¹) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, hT]
  simpa [dotProduct, Fin.sum_univ_two, gaugeSq, vecNormSq, vecDot, invSq, matVecMul,
    mulVec] using this

/-- The derivative of `γ(x) = |𝐪⁻¹ x|²`. -/
theorem hasFDerivAt_gaugeSq (h : IsShape q Λ) (x : Vec 2) :
    HasFDerivAt (gaugeSq q)
      ((2 * invSq q x 0) • (ContinuousLinearMap.proj 0 : Vec 2 →L[ℝ] ℝ) +
        (2 * invSq q x 1) • ContinuousLinearMap.proj 1) x := by
  set A := q⁻¹ * q⁻¹ with hA
  have e : gaugeSq q = fun y : Vec 2 =>
      y 0 * (A 0 0 * y 0 + A 0 1 * y 1) + y 1 * (A 1 0 * y 0 + A 1 1 * y 1) := by
    funext y
    rw [gaugeSq_eq_invSq h]
    simp [invSq, matVecMul, Fin.sum_univ_two, hA]
  have p (i : Fin 2) : HasFDerivAt (fun y : Vec 2 => y i)
      (ContinuousLinearMap.proj i : Vec 2 →L[ℝ] ℝ) x := hasFDerivAt_apply i x
  have hr (i : Fin 2) := ((p 0).const_mul (A i 0)).add ((p 1).const_mul (A i 1))
  have := ((p 0).mul (hr 0)).add ((p 1).mul (hr 1))
  rw [e]
  refine this.congr_fderiv ?_
  ext v
  have s := isSymm_invSq h 1 0
  rw [← hA] at s
  simp [invSq, matVecMul, Fin.sum_univ_two, ← hA, s]
  ring

theorem hasFDerivAt_gauss (h : IsShape q Λ) (t : ℝ) (x : Vec 2) :
    HasFDerivAt (gauss q t)
      ((-(gauss q t x * invSq q x 0 / (2 * t))) • (ContinuousLinearMap.proj 0 : Vec 2 →L[ℝ] ℝ) +
        (-(gauss q t x * invSq q x 1 / (2 * t))) • ContinuousLinearMap.proj 1) x := by
  have := (((hasFDerivAt_gaugeSq h x).neg.mul_const (4 * t)⁻¹).exp).const_mul
    (4 * Real.pi * t * q.det)⁻¹
  have e : gauss q t = fun y => (4 * Real.pi * t * q.det)⁻¹ *
      Real.exp (-gaugeSq q y * (4 * t)⁻¹) := by
    funext y
    rw [gauss, div_eq_mul_inv]
  rw [e]
  refine this.congr_fderiv ?_
  ext v
  simp
  ring

theorem grad_gauss (h : IsShape q Λ) (t : ℝ) (x : Vec 2) (j : Fin 2) :
    grad (gauss q t) x j = -(gauss q t x * invSq q x j / (2 * t)) := by
  rw [grad, (hasFDerivAt_gauss h t x).fderiv]
  fin_cases j <;> simp

theorem hess_gauss (h : IsShape q Λ) (x : Vec 2) (i j : Fin 2) :
    hess (gauss q t) x i j = gauss q t x *
      (invSq q x i * invSq q x j / (4 * t ^ 2) - (q⁻¹ * q⁻¹) i j / (2 * t)) := by
  set A := q⁻¹ * q⁻¹ with hA
  have e : (fun z => grad (gauss q t) z j) =
      fun z => gauss q t z * (A j 0 * z 0 + A j 1 * z 1) * (-(2 * t)⁻¹) := by
    funext z
    rw [grad_gauss h]
    simp [invSq, matVecMul, Fin.sum_univ_two, ← hA]
    ring
  have p (k : Fin 2) : HasFDerivAt (fun y : Vec 2 => y k)
      (ContinuousLinearMap.proj k : Vec 2 →L[ℝ] ℝ) x := hasFDerivAt_apply k x
  have hr := ((p 0).const_mul (A j 0)).add ((p 1).const_mul (A j 1))
  have := ((hasFDerivAt_gauss h t x).mul hr).mul_const (-(2 * t)⁻¹)
  change grad (fun z => grad (gauss q t) z j) x i = _
  rw [grad, e, HasFDerivAt.fderiv (f := fun z => gauss q t z * (A j 0 * z 0 + A j 1 * z 1) *
    (-(2 * t)⁻¹)) this]
  have s := isSymm_invSq h 1 0
  rw [← hA] at s
  fin_cases i <;> fin_cases j <;> simp [invSq, matVecMul, Fin.sum_univ_two, ← hA, s] <;> ring

theorem hasDerivAt_gauss_time (ht : t ≠ 0) (q : Mat 2) (x : Vec 2) :
    HasDerivAt (fun τ => gauss q τ x)
      (gauss q t x * (-t⁻¹ + gaugeSq q x / (4 * t ^ 2))) t := by
  have h1 := (hasDerivAt_inv ht).const_mul (4 * Real.pi * q.det)⁻¹
  have h2 := ((hasDerivAt_inv ht).const_mul (-(gaugeSq q x) / 4)).exp
  have e : (fun τ => gauss q τ x) = fun τ => (4 * Real.pi * q.det)⁻¹ * τ⁻¹ *
      Real.exp (-(gaugeSq q x) / 4 * τ⁻¹) := by
    funext τ
    unfold gauss
    congr 1
    · rw [← mul_inv]
      ring_nf
    · congr 1
      ring
  have e' : gauss q t x = (4 * Real.pi * q.det)⁻¹ * t⁻¹ *
      Real.exp (-(gaugeSq q x) / 4 * t⁻¹) := congrFun e t
  rw [e, e']
  refine (h1.mul h2).congr_deriv ?_
  field_simp

/-- `∂_t g_t = div (𝐪² ∇g_t)`. -/
theorem hasDerivAt_gauss_heat (h : IsShape q Λ) (ht : t ≠ 0) (x : Vec 2) :
    HasDerivAt (fun τ => gauss q τ x)
      (∑ i, ∑ j, (q * q) i j * hess (gauss q t) x i j) t := by
  refine (hasDerivAt_gauss_time ht q x).congr_deriv ?_
  set A := q⁻¹ * q⁻¹ with hA
  have hQA : (q * q) * A = 1 := by
    rw [hA, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_det' h),
      mul_nonsing_inv _ (isUnit_det' h)]
  have s : A 1 0 = A 0 1 := isSymm_invSq h 1 0
  have h00 := congrFun (congrFun hQA 0) 0
  have h01 := congrFun (congrFun hQA 0) 1
  have h10 := congrFun (congrFun hQA 1) 0
  have h11 := congrFun (congrFun hQA 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  rw [Matrix.one_apply_eq] at h00 h11
  rw [Matrix.one_apply_ne (by decide)] at h01 h10
  have hv (k : Fin 2) : (q * q) k 0 * invSq q x 0 + (q * q) k 1 * invSq q x 1 = x k := by
    have := congrFun (show (q * q) *ᵥ (A *ᵥ x) = x by rw [mulVec_mulVec, hQA, one_mulVec]) k
    simpa [mulVec, dotProduct, Fin.sum_univ_two, invSq, matVecMul, ← hA] using this
  have hg : gaugeSq q x =
      invSq q x 0 * ((q * q) 0 0 * invSq q x 0 + (q * q) 0 1 * invSq q x 1) +
        invSq q x 1 * ((q * q) 1 0 * invSq q x 0 + (q * q) 1 1 * invSq q x 1) := by
    rw [hv 0, hv 1, gaugeSq_eq_invSq h]
    ring
  have htr : (q * q) 0 0 * A 0 0 + (q * q) 0 1 * A 0 1 + (q * q) 1 0 * A 1 0 +
      (q * q) 1 1 * A 1 1 = 2 := by
    rw [s] at h00 ⊢
    linarith
  simp only [Fin.sum_univ_two, hess_gauss h, ← hA]
  rw [hg]
  field_simp
  linear_combination (4 * t * gauss q t x) * htr

end HDHC.Plane.P7
