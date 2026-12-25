import HDHCPlane.Proofs.Kernel.GaussKernel
import HDHCPlane.Proofs.Kernel.HeatPotential.Derivatives

/-!
# `f * g_{t + t'} = (f * g_t) * g_{t'}`, and the same for the gradients

Helpers for `HeatPotential.Stmt` (i), (ii), for a moderate function `f`.
-/

open MeasureTheory Set

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ t t' s : ℝ} {f : Vec 2 → ℝ}

theorem integral_gauss_shift (h : IsShape q Λ) (hs : 0 < s) (ht' : 0 < t') (x w : Vec 2) :
    ∫ z, gauss q t' (x - z) * gauss q s (z - w) = gauss q (s + t') (x - w) := by
  rw [← integral_add_right_eq_self (fun z => gauss q t' (x - z) * gauss q s (z - w)) w,
    ← integral_gauss_conv h hs ht' (x - w)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap]

theorem gauss_le_const (h : IsShape q Λ) (hs : 0 < s) (x : Vec 2) :
    gauss q s x ≤ (4 * Real.pi * s * q.det)⁻¹ := by
  have hd := det_pos' h
  refine mul_le_of_le_one_right (inv_nonneg.2 (by positivity)) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (gaugeSq_nonneg _ _)) (by positivity)

theorem moderate_gauss (h : IsShape q Λ) (hs : 0 < s) : Moderate (gauss q s) :=
  moderate_of_bounded (continuous_gauss q s).aestronglyMeasurable
    (M := (4 * Real.pi * s * q.det)⁻¹) fun x => by
      rw [abs_of_pos (gauss_pos h hs x)]
      exact gauss_le_const h hs x

/-- Fubini for `g_{t'} * (k * f)`, when `|k| ≤ M g_s`. -/
theorem gauss_conv_kernel (h : IsShape q Λ) (hf : Moderate f) (ht' : 0 < t') (hs : 0 < s)
    {k : Vec 2 → ℝ} (hk : Measurable k) {M : ℝ} (hkb : ∀ u, |k u| ≤ M * gauss q s u)
    (x : Vec 2) :
    Integrable (fun z => gauss q t' (x - z) * ∫ w, k (z - w) * f w) ∧
      ∫ z, gauss q t' (x - z) * ∫ w, k (z - w) * f w =
        ∫ w, (∫ z, gauss q t' (x - z) * k (z - w)) * f w := by
  set H : Vec 2 → Vec 2 → ℝ := fun z w => gauss q t' (x - z) * (k (z - w) * f w) with hH
  have hHm : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
    have h1 : Measurable fun p : Vec 2 × Vec 2 => gauss q t' (x - p.1) :=
      (continuous_gauss q t').measurable.comp (measurable_const.sub measurable_fst)
    have h2 : Measurable fun p : Vec 2 × Vec 2 => k (p.1 - p.2) :=
      hk.comp (measurable_fst.sub measurable_snd)
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul hf.1.comp_snd)
  have hg (w : Vec 2) : Integrable fun z => gauss q t' (x - z) * gauss q s (z - w) := by
    refine (((integrable_gauss h ht').comp_sub_left x).const_mul
      (4 * Real.pi * s * q.det)⁻¹).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_gauss q t').comp (continuous_const.sub continuous_id)).mul
        ((continuous_gauss q s).comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg h ht' _) (gauss_nonneg h hs _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (gauss_le_const h hs _) (gauss_nonneg h ht' _)
  have hb (z w : Vec 2) : ‖H z w‖ ≤
      gauss q t' (x - z) * gauss q s (z - w) * (M * |f w|) := by
    rw [hH]
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gauss_pos h ht' _)]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hkb (z - w))
      (abs_nonneg _)) (gauss_nonneg h ht' _)) (le_of_eq (by ring))
  have hsec (w : Vec 2) : Integrable fun z => H z w := by
    refine ((hg w).mul_const (M * |f w|)).mono' ?_ (ae_of_all _ fun z => hb z w)
    have h1 : Measurable fun z : Vec 2 => k (z - w) := hk.comp (measurable_id.sub_const w)
    have h2 : Continuous fun z => gauss q t' (x - z) :=
      (continuous_gauss q t').comp (continuous_const.sub continuous_id)
    exact h2.aestronglyMeasurable.mul
      (h1.aestronglyMeasurable.mul_const _)
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [integrable_prod_iff' hHm]
    refine ⟨ae_of_all _ hsec, ?_⟩
    have hmaj : Integrable fun w => M * ‖gauss q (s + t') (x - w) * f w‖ :=
      (integrable_gauss_mul h hf (add_pos hs ht') x).norm.const_mul M
    refine hmaj.mono' hHm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono (hsec w).norm ((hg w).mul_const _) fun z => hb z w).trans (le_of_eq ?_)
    rw [integral_mul_const, integral_gauss_shift h hs ht', norm_mul,
      Real.norm_of_nonneg (gauss_nonneg h (add_pos hs ht') _), Real.norm_eq_abs]
    ring
  have e1 : (fun z => ∫ w, H z w) = fun z => gauss q t' (x - z) * ∫ w, k (z - w) * f w :=
    funext fun z => integral_const_mul _ _
  refine ⟨e1 ▸ hint.integral_prod_left, ?_⟩
  rw [← e1, integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_mul_const]
  simp only [hH, mul_assoc]

/-- `f * g_{t + t'} = (f * g_t) * g_{t'}`. -/
theorem heat_semigroup (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (ht' : 0 < t')
    (x : Vec 2) :
    Integrable (fun z => gauss q t' (x - z) * heat q t f z) ∧
      heat q (t + t') f x = heat q t' (heat q t f) x := by
  have := gauss_conv_kernel h hf ht' ht (continuous_gauss q t).measurable (M := 1)
    (fun u => by rw [abs_of_pos (gauss_pos h ht u), one_mul]) x
  refine ⟨this.1, ?_⟩
  refine Eq.symm (this.2.trans (integral_congr_ae (ae_of_all _ fun w => ?_)))
  dsimp only
  rw [integral_gauss_shift h ht ht']

theorem exists_abs_grad_gauss_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 0 < t → ∀ (x : Vec 2)
      (j : Fin 2), |grad (gauss q t) x j| ≤ C * t ^ (-(1 / 2) : ℝ) * gauss q (2 * t) x := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_gauss 1
  refine ⟨C, hC0, fun Λ q h t ht x j => ?_⟩
  have h1 := hC Λ q h t ht x
  rw [norm_iteratedFDeriv_one, Nat.cast_one] at h1
  refine le_trans ?_ h1
  rw [grad, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (gauss q t) x).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (le_of_eq ?_))
  rw [Pi.norm_single, norm_one]

theorem measurable_grad_gauss (h : IsShape q Λ) (t : ℝ) (j : Fin 2) :
    Measurable fun u => grad (gauss q t) u j := by
  have e : (fun u => grad (gauss q t) u j) = fun u => -(gauss q t u * invSq q u j / (2 * t)) :=
    funext fun u => grad_gauss h t u j
  rw [e]
  have hc : Continuous fun u : Vec 2 => invSq q u j := by
    unfold invSq matVecMul
    fun_prop
  exact (((continuous_gauss q t).mul hc).div_const _).neg.measurable

/-- `∫ g_{t'}(x - z) ∇g_t(z - w) dz = ∇g_{t + t'}(x - w)`. -/
theorem integral_gauss_mul_grad (h : IsShape q Λ) (ht : 0 < t) (ht' : 0 < t') (x w : Vec 2)
    (j : Fin 2) :
    ∫ z, gauss q t' (x - z) * grad (gauss q t) (z - w) j =
      grad (gauss q (t + t')) (x - w) j := by
  have e : heat q t (gauss q t') = gauss q (t + t') := funext fun y => by
    rw [add_comm]
    exact integral_gauss_conv h ht' ht y
  rw [← e, grad_heat h (moderate_gauss h ht') ht,
    ← integral_sub_left_eq_self (fun z => grad (gauss q t) (x - w - z) j * gauss q t' z) volume x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [mul_comm, show x - w - (x - z) = z - w by abel]

/-- The semigroup identity for the gradients. -/
theorem grad_semigroup (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (ht' : 0 < t')
    (x : Vec 2) (j : Fin 2) :
    Integrable (fun z => gauss q t' (x - z) * ∫ w, grad (gauss q t) (z - w) j * f w) ∧
      ∫ w, grad (gauss q (t + t')) (x - w) j * f w =
        ∫ z, gauss q t' (x - z) * ∫ w, grad (gauss q t) (z - w) j * f w := by
  obtain ⟨C, _, hC⟩ := exists_abs_grad_gauss_le
  have := gauss_conv_kernel h hf ht' (mul_pos two_pos ht) (measurable_grad_gauss h t j)
    (fun u => hC Λ q h t ht u j) x
  refine ⟨this.1, Eq.symm (this.2.trans (integral_congr_ae (ae_of_all _ fun w => ?_)))⟩
  dsimp only
  rw [integral_gauss_mul_grad h ht ht']

end HDHC.Plane.P7
