import HDHCPlane.Proofs.Kernel.HeatPotential.Moderate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Differentiation of `f * g_t` in `(t, x)`

Helpers for `HeatPotential.Stmt`. The kernels `a(t, x) g_t(x)`, where `a` is a polynomial in `t⁻¹,
x_0, x_1`, are closed under `∂_t` and `∂_x`, and have Gaussian decay locally uniformly in `(t, x)`.
So their convolutions with a moderate function are smooth on `t > 0`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P7

/-- The polynomials in `t⁻¹, x_0, x_1`. -/
inductive IsCoef : (ℝ × Vec 2 → ℝ) → Prop
  | const (c : ℝ) : IsCoef fun _ => c
  | invTime : IsCoef fun p => p.1⁻¹
  | coord (i : Fin 2) : IsCoef fun p => p.2 i
  | add {a b : ℝ × Vec 2 → ℝ} : IsCoef a → IsCoef b → IsCoef fun p => a p + b p
  | mul {a b : ℝ × Vec 2 → ℝ} : IsCoef a → IsCoef b → IsCoef fun p => a p * b p

theorem IsCoef.measurable {a : ℝ × Vec 2 → ℝ} (ha : IsCoef a) : Measurable a := by
  induction ha with
  | const c => exact measurable_const
  | invTime => exact measurable_fst.inv
  | coord i => exact (measurable_pi_apply i).comp measurable_snd
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'

theorem IsCoef.bound {a : ℝ × Vec 2 → ℝ} (ha : IsCoef a) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ x, |a (t, x)| ≤ C * (1 + ‖x‖) ^ n := by
  induction ha with
  | const c => exact ⟨|c|, 0, abs_nonneg _, fun _ _ _ => by simp⟩
  | invTime =>
    refine ⟨t₀⁻¹, 0, inv_nonneg.2 ht₀.le, fun t ht x => ?_⟩
    rw [pow_zero, mul_one, abs_of_pos (inv_pos.2 (ht₀.trans_le ht))]
    exact inv_anti₀ ht₀ ht
  | coord i =>
    refine ⟨1, 1, zero_le_one, fun t _ x => ?_⟩
    rw [one_mul, pow_one, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans (by linarith)
  | add _ _ h h' =>
    obtain ⟨C, n, hC, h⟩ := h
    obtain ⟨D, m, hD, h'⟩ := h'
    refine ⟨C + D, max n m, add_nonneg hC hD, fun t ht x => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add
      ((h t ht x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC))
      ((h' t ht x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hD))
  | mul _ _ h h' =>
    obtain ⟨C, n, hC, h⟩ := h
    obtain ⟨D, m, hD, h'⟩ := h'
    refine ⟨C * D, n + m, mul_nonneg hC hD, fun t ht x => ?_⟩
    rw [abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t ht x) (h' t ht x) (abs_nonneg _)
      (mul_nonneg hC (pow_nonneg (by positivity) _))

/-- The kernel `a(t, x) g_t(x)`. -/
noncomputable def ker (q : Mat 2) (a : ℝ × Vec 2 → ℝ) (p : ℝ × Vec 2) : ℝ :=
  a p * gauss q p.1 p.2

/-- `∫ a(t, x - z) g_t(x - z) f(z) dz` as a function of `p = (t, x)`. -/
noncomputable def conv (q : Mat 2) (a : ℝ × Vec 2 → ℝ) (f : Vec 2 → ℝ) (p : ℝ × Vec 2) : ℝ :=
  ∫ z, ker q a (p.1, p.2 - z) * f z

/-- The three derivatives, `dt`, `dx_0`, `dx_1`. -/
noncomputable def dirs : Fin 3 → (ℝ × Vec 2 →L[ℝ] ℝ) :=
  ![ContinuousLinearMap.fst ℝ ℝ (Vec 2),
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Vec 2)),
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ (Vec 2))]

variable {q : Mat 2} {Λ : ℝ} {a : ℝ × Vec 2 → ℝ} {f : Vec 2 → ℝ}

theorem measurable_ker (ha : IsCoef a) (t : ℝ) (x : Vec 2) :
    Measurable fun z => ker q a (t, x - z) := by
  have h1 : Measurable fun z : Vec 2 => (t, x - z) :=
    measurable_const.prodMk (measurable_const.sub measurable_id)
  exact (ha.measurable.comp h1).mul
    ((continuous_gauss q t).measurable.comp (measurable_const.sub measurable_id))

/-- Gaussian decay in `z`, locally uniformly in `(t, x)`. -/
theorem ker_bound (h : IsShape q Λ) (ha : IsCoef a) {t₀ t₁ ρ : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t₁) (hρ : 0 ≤ ρ) :
    ∃ (C c : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < c ∧ ∀ t ∈ Icc t₀ t₁, ∀ x : Vec 2, ‖x‖ ≤ ρ → ∀ z,
      |ker q a (t, x - z)| ≤ C * (1 + ‖z‖) ^ n * Real.exp (-(c * ‖z‖ ^ 2)) := by
  obtain ⟨C, n, hC, hb⟩ := ha.bound ht₀
  have hd := det_pos' h
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_lambda h)
  have ht₁ : 0 < t₁ := ht₀.trans_le ht
  set c : ℝ := 1 / (8 * t₁ * Λ ^ 2) with hc
  refine ⟨C * (1 + ρ) ^ n * ((4 * Real.pi * t₀ * q.det)⁻¹ * Real.exp (c * (2 * ρ ^ 2))), c, n,
    ?_, by positivity, fun t htt x hx z => ?_⟩
  · have : 0 ≤ (1 + ρ) ^ n := by positivity
    have : 0 ≤ (4 * Real.pi * t₀ * q.det)⁻¹ := inv_nonneg.2 (by positivity)
    positivity
  have ht0 : 0 < t := ht₀.trans_le htt.1
  have h1 : |a (t, x - z)| ≤ C * (1 + ρ) ^ n * (1 + ‖z‖) ^ n := by
    refine (hb t htt.1 (x - z)).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC
    have := norm_sub_le x z
    nlinarith [norm_nonneg z, mul_nonneg hρ (norm_nonneg z)]
  have h2 : gauss q t (x - z) ≤
      (4 * Real.pi * t₀ * q.det)⁻¹ * Real.exp (c * (2 * ρ ^ 2)) * Real.exp (-(c * ‖z‖ ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add, gauss]
    refine mul_le_mul (inv_anti₀ (by positivity) ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (inv_nonneg.2 (by positivity))
    · have := htt.1
      gcongr
    have h3 : ‖z‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ρ ^ 2 := by
      have h4 : ‖z‖ ≤ ‖x - z‖ + ρ := by
        have := norm_le_norm_add_norm_sub' z x
        rw [norm_sub_rev] at this
        linarith
      have h5 := pow_le_pow_left₀ (norm_nonneg z) h4 2
      nlinarith [sq_nonneg (‖x - z‖ - ρ)]
    have h6 := norm_sq_le_gaugeSq h (x - z)
    have h7 := gaugeSq_nonneg q (x - z)
    have h8 : c * ‖x - z‖ ^ 2 ≤ gaugeSq q (x - z) / (4 * t) := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : ‖x - z‖ ^ 2 * (4 * t) ≤ Λ ^ 2 * gaugeSq q (x - z) * (4 * t₁) :=
        mul_le_mul h6 (by linarith [htt.2]) (by positivity) (by positivity)
      have h10 : 0 ≤ gaugeSq q (x - z) * (t₁ * Λ ^ 2) := by positivity
      linarith
    have h11 : c * ‖z‖ ^ 2 ≤ c * (2 * ‖x - z‖ ^ 2 + 2 * ρ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [neg_div]
    have h12 : c * (2 * ‖x - z‖ ^ 2) ≤ 2 * (gaugeSq q (x - z) / (4 * t)) := by
      linarith
    -- `c ‖x - z‖²` is at most half of the exponent
    have h13 : c * ‖x - z‖ ^ 2 ≤ gaugeSq q (x - z) / (4 * t) / 2 := by
      have e : c = 1 / (8 * t₁ * Λ ^ 2) := hc
      rw [e, div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : ‖x - z‖ ^ 2 * (4 * t * 2) ≤ Λ ^ 2 * gaugeSq q (x - z) * (8 * t₁) :=
        mul_le_mul h6 (by linarith [htt.2]) (by positivity) (by positivity)
      linarith
    linarith
  rw [ker, abs_mul, abs_of_pos (gauss_pos h ht0 _)]
  refine (mul_le_mul h1 h2 (gauss_nonneg h ht0 _) ?_).trans (le_of_eq (by ring))
  have : 0 ≤ (1 + ρ) ^ n := by positivity
  positivity

theorem integrable_ker_mul (h : IsShape q Λ) (hf : Moderate f) (ha : IsCoef a) {t : ℝ}
    (ht : 0 < t) (x : Vec 2) : Integrable fun z => ker q a (t, x - z) * f z := by
  obtain ⟨C, c, n, _, hc, hb⟩ := ker_bound h ha ht le_rfl (norm_nonneg x)
  exact hf.integrable_mul (measurable_ker ha t x).aestronglyMeasurable hc
    (hb t ⟨le_rfl, le_rfl⟩ x le_rfl)

/-- The coefficients of the derivatives of `g_t(x)` in `t, x_0, x_1`. -/
noncomputable def gaussCoef (q : Mat 2) : Fin 3 → ℝ × Vec 2 → ℝ :=
  ![fun p => -p.1⁻¹ + gaugeSq q p.2 / 4 * (p.1⁻¹ * p.1⁻¹),
    fun p => -(invSq q p.2 0) / 2 * p.1⁻¹,
    fun p => -(invSq q p.2 1) / 2 * p.1⁻¹]

theorem isCoef_gaussCoef (q : Mat 2) (m : Fin 3) : IsCoef (gaussCoef q m) := by
  have hc (i : Fin 2) := IsCoef.coord i
  have lin (c d : ℝ) : IsCoef fun p : ℝ × Vec 2 => c * p.2 0 + d * p.2 1 :=
    ((IsCoef.const c).mul (hc 0)).add ((IsCoef.const d).mul (hc 1))
  have hγ : IsCoef fun p : ℝ × Vec 2 => gaugeSq q p.2 := by
    have := ((lin (q⁻¹ 0 0) (q⁻¹ 0 1)).mul (lin (q⁻¹ 0 0) (q⁻¹ 0 1))).add
      ((lin (q⁻¹ 1 0) (q⁻¹ 1 1)).mul (lin (q⁻¹ 1 0) (q⁻¹ 1 1)))
    have e : (fun p : ℝ × Vec 2 => gaugeSq q p.2) = fun p =>
        (q⁻¹ 0 0 * p.2 0 + q⁻¹ 0 1 * p.2 1) * (q⁻¹ 0 0 * p.2 0 + q⁻¹ 0 1 * p.2 1) +
          (q⁻¹ 1 0 * p.2 0 + q⁻¹ 1 1 * p.2 1) * (q⁻¹ 1 0 * p.2 0 + q⁻¹ 1 1 * p.2 1) := by
      funext p
      simp only [gaugeSq, vecNormSq_two, matVecMul, Fin.sum_univ_two, sq]
    rw [e]
    exact this
  have hdx (j : Fin 2) : IsCoef fun p : ℝ × Vec 2 => -(invSq q p.2 j) / 2 * p.1⁻¹ := by
    have := ((lin (-((q⁻¹ * q⁻¹) j 0) / 2) (-((q⁻¹ * q⁻¹) j 1) / 2))).mul IsCoef.invTime
    have e : (fun p : ℝ × Vec 2 => -(invSq q p.2 j) / 2 * p.1⁻¹) = fun p =>
        (-((q⁻¹ * q⁻¹) j 0) / 2 * p.2 0 + -((q⁻¹ * q⁻¹) j 1) / 2 * p.2 1) * p.1⁻¹ := by
      funext p
      simp only [invSq, matVecMul, Fin.sum_univ_two]
      ring
    rw [e]
    exact this
  fin_cases m
  · have h1 := (IsCoef.const (-1)).mul IsCoef.invTime
    have h2 := (hγ.mul (IsCoef.const 4⁻¹)).mul (IsCoef.invTime.mul IsCoef.invTime)
    have e : gaussCoef q 0 = fun p =>
        -1 * p.1⁻¹ + gaugeSq q p.2 * 4⁻¹ * (p.1⁻¹ * p.1⁻¹) := by
      funext p
      simp only [gaussCoef, Matrix.cons_val_zero]
      ring
    change IsCoef (gaussCoef q 0)
    rw [e]
    exact h1.add h2
  · exact hdx 0
  · exact hdx 1

/-- The joint derivative of `g_t(x)`. -/
theorem hasFDerivAt_gauss_joint (h : IsShape q Λ) {p : ℝ × Vec 2} (hp : 0 < p.1) :
    HasFDerivAt (fun p : ℝ × Vec 2 => gauss q p.1 p.2)
      (∑ m, (gaussCoef q m p * gauss q p.1 p.2) • dirs m) p := by
  have hd := det_pos' h
  have ht : p.1 ≠ 0 := hp.ne'
  have h1 : HasFDerivAt (fun p : ℝ × Vec 2 => p.1⁻¹)
      (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Vec 2)) p :=
    (hasDerivAt_inv ht).comp_hasFDerivAt p hasFDerivAt_fst
  have h2 := (hasFDerivAt_gaugeSq h p.2).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h3 := ((h2.mul h1).const_mul (-4⁻¹ : ℝ)).exp
  have h4 := (h1.const_mul (4 * Real.pi * q.det)⁻¹).mul h3
  have e : (fun p : ℝ × Vec 2 => gauss q p.1 p.2) = fun p =>
      ((4 * Real.pi * q.det)⁻¹ * p.1⁻¹) * Real.exp (-4⁻¹ * (gaugeSq q p.2 * p.1⁻¹)) := by
    funext p
    unfold gauss
    congr 1
    · rw [← mul_inv]; ring_nf
    · congr 1; ring
  have e' : gauss q p.1 p.2 = ((4 * Real.pi * q.det)⁻¹ * p.1⁻¹) *
      Real.exp (-4⁻¹ * (gaugeSq q p.2 * p.1⁻¹)) := congrFun e p
  rw [e]
  refine h4.congr_fderiv ?_
  ext v <;> simp [dirs, gaussCoef, Fin.sum_univ_three, e'] <;> ring

/-- One differentiation: if `a` has the derivative `(a_0, a_1, a_2)`, then `a g` has the derivative
with the kernels `(a_m + a b_m) g`, `b = gaussCoef q`. -/
theorem hasFDerivAt_ker (h : IsShape q Λ) {a' : Fin 3 → ℝ × Vec 2 → ℝ} {p : ℝ × Vec 2}
    (hp : 0 < p.1) (ha : HasFDerivAt a (∑ m, a' m p • dirs m) p) :
    HasFDerivAt (ker q a) (∑ m, ker q (fun p => a' m p + a p * gaussCoef q m p) p • dirs m) p := by
  have := ha.mul (hasFDerivAt_gauss_joint h hp)
  refine this.congr_fderiv ?_
  simp only [ker, Fin.sum_univ_three, smul_add, smul_smul]
  module

theorem exists_deriv_coef (ha : IsCoef a) :
    ∃ a' : Fin 3 → ℝ × Vec 2 → ℝ, (∀ m, IsCoef (a' m)) ∧
      ∀ p : ℝ × Vec 2, p.1 ≠ 0 → HasFDerivAt a (∑ m, a' m p • dirs m) p := by
  induction ha with
  | const c =>
    refine ⟨fun _ _ => 0, fun _ => IsCoef.const 0, fun p _ => ?_⟩
    simp only [zero_smul, Finset.sum_const_zero]
    exact hasFDerivAt_const c p
  | invTime =>
    refine ⟨![fun p => -1 * (p.1⁻¹ * p.1⁻¹), fun _ => 0, fun _ => 0], fun m => ?_, fun p hp => ?_⟩
    · fin_cases m
      · exact (IsCoef.const (-1)).mul (IsCoef.invTime.mul IsCoef.invTime)
      · exact IsCoef.const 0
      · exact IsCoef.const 0
    have := (hasDerivAt_inv hp).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    refine this.congr_fderiv ?_
    ext v <;> simp [dirs, Fin.sum_univ_three, sq]
  | coord i =>
    refine ⟨fun m _ => if m = Fin.succ i then 1 else 0, fun m => IsCoef.const _, fun p _ => ?_⟩
    have e : ∑ m : Fin 3, (if m = Fin.succ i then (1 : ℝ) else 0) • dirs m =
        dirs (Fin.succ i) := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e]
    have := (hasFDerivAt_apply (𝕜 := ℝ) i p.2).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    refine this.congr_fderiv ?_
    fin_cases i <;> rfl
  | add _ _ h h' =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨d, hd, h'⟩ := h'
    refine ⟨fun m p => c m p + d m p, fun m => (hc m).add (hd m), fun p hp => ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    exact (h p hp).add (h' p hp)
  | @mul a b ha hb h h' =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨d, hd, h'⟩ := h'
    refine ⟨fun m p => a p * d m p + b p * c m p,
      fun m => (ha.mul (hd m)).add (hb.mul (hc m)), fun p hp => ?_⟩
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact (h p hp).mul (h' p hp)

/-- Differentiation under the integral. -/
theorem hasFDerivAt_conv (h : IsShape q Λ) (hf : Moderate f) (ha : IsCoef a)
    {D : Fin 3 → ℝ × Vec 2 → ℝ} (hD : ∀ m, IsCoef (D m))
    (hd : ∀ p : ℝ × Vec 2, 0 < p.1 → HasFDerivAt (ker q a) (∑ m, ker q (D m) p • dirs m) p)
    {p : ℝ × Vec 2} (hp : 0 < p.1) :
    HasFDerivAt (conv q a f) (∑ m, conv q (D m) f p • dirs m) p := by
  set t₀ := p.1 / 2 with ht₀
  set t₁ := 2 * p.1 with ht₁
  set ρ := ‖p.2‖ + 1 with hρ
  have ht0 : 0 < t₀ := by rw [ht₀]; positivity
  have ht01 : t₀ ≤ t₁ := by rw [ht₀, ht₁]; linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  choose C c n hC hc hb using fun m => ker_bound h (hD m) ht0 ht01 hρ0
  set s : Set (ℝ × Vec 2) := Ioo t₀ t₁ ×ˢ Metric.ball p.2 1 with hs
  have hsn : s ∈ nhds p := by
    refine prod_mem_nhds (Ioo_mem_nhds ?_ ?_) (Metric.ball_mem_nhds _ one_pos)
    · rw [ht₀]; linarith
    · rw [ht₁]; linarith
  set F' : ℝ × Vec 2 → Vec 2 → (ℝ × Vec 2 →L[ℝ] ℝ) :=
    fun p z => ∑ m, (ker q (D m) (p.1, p.2 - z) * f z) • dirs m with hF'
  set bound : Vec 2 → ℝ := fun z => ∑ m, ‖(C m * (1 + ‖z‖) ^ (n m) *
    Real.exp (-(c m * ‖z‖ ^ 2))) * f z‖ * ‖dirs m‖ with hbound
  have hbi : Integrable bound := by
    refine integrable_finsetSum _ fun m _ => ((hf.integrable_mul (by fun_prop)
      (C := C m) (n := n m) (hc m) fun z => ?_).norm.mul_const _)
    have := hC m
    rw [abs_of_nonneg (by positivity)]
  have hF'int : ∀ m, Integrable fun z => ker q (D m) (p.1, p.2 - z) * f z := fun m =>
    integrable_ker_mul h hf (hD m) hp p.2
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun p z => ker q a (p.1, p.2 - z) * f z) (F' := F') (bound := bound) (x₀ := p)
    (μ := volume) hsn
    (Filter.Eventually.of_forall fun x => (measurable_ker ha x.1 x.2).aestronglyMeasurable.mul hf.1)
    (integrable_ker_mul h hf ha hp p.2)
    (by
      refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
      exact (hF'int m).aestronglyMeasurable.smul_const _)
    (ae_of_all _ fun z x hx => by
      have hxt : x.1 ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hx.1
      have hxρ : ‖x.2‖ ≤ ρ := by
        have h1 := hx.2
        rw [Metric.mem_ball, dist_eq_norm] at h1
        have h2 := norm_le_norm_add_norm_sub' x.2 p.2
        rw [hρ]; linarith
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (hb m x.1 hxt x.2 hxρ z).trans (le_abs_self _))
    hbi
    (ae_of_all _ fun z x hx => by
      have hx1 : 0 < x.1 := ht0.trans hx.1.1
      have hmap : HasFDerivAt (fun p : ℝ × Vec 2 => (p.1, p.2 - z))
          (ContinuousLinearMap.id ℝ (ℝ × Vec 2)) x :=
        ((hasFDerivAt_id x).sub_const ((0 : ℝ), z)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p => by simp [Prod.ext_iff])
      have := ((hd (x.1, x.2 - z) hx1).comp x hmap).mul_const (f z)
      refine this.congr_fderiv ?_
      simp only [hF', ContinuousLinearMap.comp_id, Finset.smul_sum, smul_smul, mul_comm (f z)])
  have e : ∫ z, F' p z = ∑ m, conv q (D m) f p • dirs m := by
    simp only [hF']
    rw [integral_finsetSum _ fun m _ => (hF'int m).smul_const _]
    exact Finset.sum_congr rfl fun m _ => integral_smul_const _ _
  rw [e] at key
  exact key

/-- `∫ a(t, x - z) g_t(x - z) f(z) dz` is smooth in `(t, x)` on `t > 0`. -/
theorem contDiffOn_conv (h : IsShape q Λ) (hf : Moderate f) (ha : IsCoef a) :
    ContDiffOn ℝ ∞ (conv q a f) (Ioi 0 ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro n
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec 2))) := isOpen_Ioi.prod isOpen_univ
  -- the derivative of a convolution is a sum of convolutions
  have step : ∀ a : ℝ × Vec 2 → ℝ, IsCoef a → ∃ D : Fin 3 → ℝ × Vec 2 → ℝ,
      (∀ m, IsCoef (D m)) ∧ ∀ p : ℝ × Vec 2, 0 < p.1 →
        HasFDerivAt (conv q a f) (∑ m, conv q (D m) f p • dirs m) p := by
    intro a ha
    obtain ⟨a', ha', hda⟩ := exists_deriv_coef ha
    have hD : ∀ m, IsCoef fun p => a' m p + a p * gaussCoef q m p := fun m =>
      (ha' m).add (ha.mul (isCoef_gaussCoef q m))
    exact ⟨_, hD, fun p hp => hasFDerivAt_conv h hf ha hD
      (fun x hx => hasFDerivAt_ker h hx (hda x hx.ne')) hp⟩
  induction n generalizing a with
  | zero =>
    obtain ⟨D, _, hD⟩ := step a ha
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hD p hp.1).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨D, hDc, hD⟩ := step a ha
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hD p hp.1).differentiableAt.differentiableWithinAt,
      fun hn => absurd hn (WithTop.natCast_ne_top n), ?_⟩
    have e : EqOn (fderiv ℝ (conv q a f)) (fun p => ∑ m, conv q (D m) f p • dirs m)
        (Ioi 0 ×ˢ univ) := fun p hp => (hD p hp.1).fderiv
    refine ContDiffOn.congr ?_ e
    exact ContDiffOn.sum fun m _ => (ih (hDc m)).smul contDiffOn_const

end HDHC.Plane.P7
