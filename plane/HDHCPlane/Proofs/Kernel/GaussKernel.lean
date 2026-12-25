import HDHCPlane.Statements.Kernel.GaussKernel
import HDHCPlane.Proofs.Kernel.GaussKernel.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Lemma `l:kernel` (i): proof of `GaussKernel.Stmt`

The bounds of the derivatives come from `g_t(x) = c G(L x)`, with `G(u) = e^{-|u|²/2}`, `L = 𝐪⁻¹ /
√(2 t)`, `‖L‖ ≤ t^{-1/2}`, and the Hermite polynomials.
-/

open MeasureTheory Matrix Polynomial

namespace HDHC.Plane

namespace P7

variable {q : Mat 2} {Λ t : ℝ}

/-- A polynomial times `e^{-a²/4}` is bounded. -/
theorem exists_bound_eval_mul_exp (p : ℝ[X]) :
    ∃ C : ℝ, ∀ a : ℝ, |p.eval a| * Real.exp (-(a ^ 2 / 4)) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨C, hC⟩ := hp
    obtain ⟨D, hD⟩ := hr
    refine ⟨C + D, fun a => ?_⟩
    rw [eval_add]
    refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le) ?_
    rw [add_mul]
    exact add_le_add (hC a) (hD a)
  | monomial k c =>
    refine ⟨|c| * (1 + 4 ^ k * k.factorial), fun a => ?_⟩
    rw [eval_monomial, abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have h1 : |a| ^ k ≤ 1 + (a ^ 2) ^ k := by
      rw [← sq_abs a, ← pow_mul]
      rcases le_total |a| 1 with h | h
      · exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg _) h) (by positivity)
      · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h (by omega))
    have h2 : (a ^ 2) ^ k * Real.exp (-(a ^ 2 / 4)) ≤ 4 ^ k * k.factorial := by
      have := Real.pow_div_factorial_le_exp (a ^ 2 / 4) (by positivity) k
      rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h3 : Real.exp (-(a ^ 2 / 4)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := sq_nonneg a; linarith)
    calc |a| ^ k * Real.exp (-(a ^ 2 / 4))
        ≤ (1 + (a ^ 2) ^ k) * Real.exp (-(a ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ 1 + 4 ^ k * k.factorial := by
          rw [add_mul, one_mul]
          exact add_le_add h3 h2

/-- The derivatives of `e^{-a²/2}` are bounded by `e^{-a²/4}`. -/
theorem exists_bound_iteratedDeriv_gaussian (n : ℕ) :
    ∃ C : ℝ, ∀ a : ℝ, |iteratedDeriv n (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) a| ≤
      C * Real.exp (-(a ^ 2 / 4)) := by
  obtain ⟨C, hC⟩ := exists_bound_eval_mul_exp ((hermite n).map (algebraMap ℤ ℝ))
  refine ⟨C, fun a => ?_⟩
  have e : Real.exp (-(a ^ 2 / 2)) = Real.exp (-(a ^ 2 / 4)) * Real.exp (-(a ^ 2 / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have e' : aeval a (hermite n) = ((hermite n).map (algebraMap ℤ ℝ)).eval a := by
    rw [aeval_def, eval_map]
  rw [iteratedDeriv_eq_iterate, deriv_gaussian_eq_hermite_mul_gaussian, e, abs_mul, abs_mul,
    abs_neg_one_pow, one_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), e',
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC a) (Real.exp_pos _).le

/-- The derivatives of `e^{-|u|²/2}` in the plane are bounded by `e^{-|u|²/4}`. -/
theorem exists_bound_iteratedFDeriv_gaussian (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec 2,
      ‖iteratedFDeriv ℝ j (fun v : Vec 2 =>
          Real.exp (-(v 0 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2))) u‖ ≤
        C * Real.exp (-(vecNormSq u) / 4) := by
  set f : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const _).neg
  choose B hB using exists_bound_iteratedDeriv_gaussian
  have hB0 (n : ℕ) : 0 ≤ B n := by
    have := (abs_nonneg _).trans (hB n 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i * B (j - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 _)) (hB0 _),
    fun u => ?_⟩
  have hpr (k : Fin 2) (n : ℕ) : ‖iteratedFDeriv ℝ n (fun v : Vec 2 => f (v k)) u‖ ≤
      B n * Real.exp (-(u k ^ 2 / 4)) := by
    set π : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj k with hπ
    have e : (fun v : Vec 2 => f (v k)) = f ∘ π := rfl
    have hπ1 : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact norm_le_pi_norm v k
    rw [e, π.iteratedFDeriv_comp_right hfs u (i := n) (by exact_mod_cast le_top)]
    refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (hB n (u k))
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hπ1
  have hcd (k : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun v : Vec 2 => f (v k) :=
    hfs.comp (contDiff_apply ℝ ℝ k)
  refine le_trans (norm_iteratedFDeriv_mul_le (hcd 0) (hcd 1) u (n := j)
    (by exact_mod_cast le_top)) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : Real.exp (-(vecNormSq u) / 4) =
      Real.exp (-(u 0 ^ 2 / 4)) * Real.exp (-(u 1 ^ 2 / 4)) := by
    rw [← Real.exp_add, vecNormSq_two]; ring_nf
  rw [e]
  have := mul_le_mul (hpr 0 i) (hpr 1 (j - i)) (norm_nonneg _)
    (mul_nonneg (hB0 _) (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (j.choose i))
  refine le_trans (le_of_eq (by ring)) (le_trans this (le_of_eq (by ring)))

/-- `|∇^j g_t| ≤ C_j t^{-j/2} g_{2 t}`, with `C_j` numerical. -/
theorem exists_bound_iteratedFDeriv_gauss (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 0 < t → ∀ x,
      ‖iteratedFDeriv ℝ j (gauss q t) x‖ ≤ C * t ^ (-(j / 2) : ℝ) * gauss q (2 * t) x := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_gaussian j
  refine ⟨2 * C, by positivity, fun Λ q h t ht x => ?_⟩
  have hd := det_pos' h
  set G : Vec 2 → ℝ := fun v => Real.exp (-(v 0 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2)) with hG
  set L : Vec 2 →L[ℝ] Vec 2 := (√(2 * t))⁻¹ • (invEquiv h : Vec 2 →L[ℝ] Vec 2) with hL
  have hs : (√(2 * t))⁻¹ ^ 2 = (2 * t)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hLx (y : Vec 2) : vecNormSq (L y) = gaugeSq q y / (2 * t) := by
    have e : L y = (√(2 * t))⁻¹ • matVecMul q⁻¹ y := rfl
    rw [e, gaugeSq, vecNormSq_two, vecNormSq_two, div_eq_inv_mul, ← hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hLn : ‖L‖ ≤ (√t)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h1 : ‖L y‖ ^ 2 ≤ ((√t)⁻¹ * ‖y‖) ^ 2 := by
      refine le_trans (norm_sq_le_vecNormSq _) ?_
      rw [hLx, mul_pow, inv_pow, Real.sq_sqrt ht.le, div_le_iff₀ (by positivity)]
      refine le_trans (gaugeSq_le_norm h y) (le_of_eq ?_)
      field_simp
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine ContDiff.mul ?_ ?_
    all_goals exact Real.contDiff_exp.comp (((contDiff_apply ℝ ℝ _).pow 2).div_const _).neg
  have e : gauss q t = (4 * Real.pi * t * q.det)⁻¹ • (G ∘ L) := by
    funext y
    have : Real.exp (-gaugeSq q y / (4 * t)) = G (L y) := by
      rw [hG]
      dsimp only
      rw [← Real.exp_add]
      congr 1
      have := hLx y
      rw [vecNormSq_two] at this
      rw [show -((L y) 0 ^ 2 / 2) + -((L y) 1 ^ 2 / 2) = -((L y) 0 ^ 2 + (L y) 1 ^ 2) / 2 by ring,
        this]
      field_simp
      ring
    rw [gauss, this]
    rfl
  have hc : 0 ≤ (4 * Real.pi * t * q.det)⁻¹ := by positivity
  rw [e, iteratedFDeriv_const_smul_apply (i := j) (f := G ∘ L)
      ((hGs.comp L.contDiff).contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg hc,
    L.iteratedFDeriv_comp_right hGs x (i := j) (by exact_mod_cast le_top)]
  have h1 : ‖(iteratedFDeriv ℝ j G (L x)).compContinuousLinearMap fun _ => L‖ ≤
      C * Real.exp (-(vecNormSq (L x)) / 4) * (√t)⁻¹ ^ j := by
    refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
    refine mul_le_mul (hC (L x)) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hC0 (Real.exp_pos _).le)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLn j
  refine le_trans (mul_le_mul_of_nonneg_left h1 hc) (le_of_eq ?_)
  have hp : (√t)⁻¹ ^ j = t ^ (-(j / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have he : Real.exp (-(vecNormSq (L x)) / 4) = Real.exp (-gaugeSq q x / (4 * (2 * t))) := by
    rw [hLx]; congr 1; field_simp
  rw [hp, he, gauss]
  field_simp

/-- `‖𝐪² ∇g_t‖_{L¹} ≤ √2 Λ t^{-1/2}`. -/
theorem integral_flux_gauss_le (h : IsShape q Λ) (ht : 0 < t) :
    Integrable (fun x => vecLen (matVecMul (q * q) (grad (gauss q t) x))) ∧
      ∫ x, vecLen (matVecMul (q * q) (grad (gauss q t) x)) ≤ √2 * Λ * t ^ (-(1 / 2) : ℝ) := by
  have hd := det_pos' h
  have hΛ : 0 ≤ Λ := le_trans zero_le_one (one_le_lambda h)
  have hflux (x : Vec 2) : matVecMul (q * q) (grad (gauss q t) x) =
      (-(gauss q t x / (2 * t))) • x := by
    have e : grad (gauss q t) x = (-(gauss q t x / (2 * t))) • invSq q x := by
      funext j
      rw [grad_gauss h, Pi.smul_apply, smul_eq_mul]
      ring
    have hx : (q * q) *ᵥ ((q⁻¹ * q⁻¹) *ᵥ x) = x := by
      rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_det' h),
        mul_nonsing_inv _ (isUnit_det' h), one_mulVec]
    change (q * q) *ᵥ _ = _
    rw [e, mulVec_smul]
    exact congrArg _ hx
  have hle (x : Vec 2) : vecLen (matVecMul (q * q) (grad (gauss q t) x)) ≤
      √2 * Λ * t ^ (-(1 / 2) : ℝ) * gauss q (2 * t) x := by
    set a := √(gaugeSq q x / (2 * t)) with ha
    have ha2 : a ^ 2 = gaugeSq q x / (2 * t) :=
      Real.sq_sqrt (div_nonneg (gaugeSq_nonneg _ _) (by positivity))
    have hg : 0 ≤ gauss q t x / (2 * t) := div_nonneg (gauss_nonneg h ht x) (by positivity)
    have hlen : vecLen (matVecMul (q * q) (grad (gauss q t) x)) =
        gauss q t x / (2 * t) * √(vecNormSq x) := by
      rw [hflux, vecLen]
      have : vecNormSq ((-(gauss q t x / (2 * t))) • x) =
          (gauss q t x / (2 * t)) ^ 2 * vecNormSq x := by
        simp only [vecNormSq_two, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg]
    have hx : √(vecNormSq x) ≤ Λ * (√(2 * t) * a) := by
      have h1 : √(2 * t) * a = √(gaugeSq q x) := by
        rw [ha, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      rw [h1]
      refine le_trans (Real.sqrt_le_sqrt (vecNormSq_le_gaugeSq h x)) (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ]
    have hae : a * Real.exp (-(a ^ 2 / 4)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [sq_nonneg (a - 2)]
    have hg1 : gauss q t x = 2 * gauss q (2 * t) x * Real.exp (-(a ^ 2 / 4)) := by
      have e2 : Real.exp (-gaugeSq q x / (4 * t)) =
          Real.exp (-gaugeSq q x / (4 * (2 * t))) * Real.exp (-(a ^ 2 / 4)) := by
        rw [← Real.exp_add, ha2]
        congr 1
        field_simp
        ring
      unfold gauss
      rw [e2]
      field_simp
    have hst : t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ := by
      rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have h2 : √(2 * t) = √2 * √t := Real.sqrt_mul (by norm_num) t
    have hg2 := gauss_nonneg h (mul_pos two_pos ht) x
    rw [hlen]
    refine le_trans (mul_le_mul_of_nonneg_left hx hg) ?_
    rw [hg1, hst]
    have e3 : 2 * gauss q (2 * t) x * Real.exp (-(a ^ 2 / 4)) / (2 * t) * (Λ * (√(2 * t) * a)) =
        √2 * Λ * (√t)⁻¹ * gauss q (2 * t) x * (a * Real.exp (-(a ^ 2 / 4))) := by
      have hst0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      have hss : √t ^ 2 = t := Real.sq_sqrt ht.le
      rw [h2]
      field_simp
      rw [hss]
      ring
    rw [e3]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hΛ)
        (inv_nonneg.2 (Real.sqrt_nonneg _))) hg2) hae
  have hint : Integrable fun x => √2 * Λ * t ^ (-(1 / 2) : ℝ) * gauss q (2 * t) x :=
    (integrable_gauss h (mul_pos two_pos ht)).const_mul _
  have hcont : Continuous fun x => vecLen (matVecMul (q * q) (grad (gauss q t) x)) := by
    simp_rw [hflux]
    have := continuous_gauss q t
    unfold vecLen vecNormSq vecDot
    fun_prop
  have hnn (x : Vec 2) : 0 ≤ vecLen (matVecMul (q * q) (grad (gauss q t) x)) := Real.sqrt_nonneg _
  have hI : Integrable fun x => vecLen (matVecMul (q * q) (grad (gauss q t) x)) :=
    hint.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hnn x)]; exact hle x)
  refine ⟨hI, le_trans (integral_mono hI hint hle) (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_gauss h (mul_pos two_pos ht), mul_one]

end P7

open P7 in
/-- `l:kernel` (i). -/
theorem GaussKernel.proof : GaussKernel.Stmt := by
  refine ⟨fun Λ q h t ht => ⟨contDiff_gauss q t, gauss_pos h ht, integrable_gauss h ht,
    integral_gauss h ht, fun t' ht' x => integral_gauss_conv h ht ht' x,
    fun x => hasDerivAt_gauss_heat h ht.ne' x⟩, fun j => ?_, √2, fun Λ q h t ht => ?_⟩
  · obtain ⟨C, _, hC⟩ := exists_bound_iteratedFDeriv_gauss j
    exact ⟨C, hC⟩
  · exact integral_flux_gauss_le h ht

end HDHC.Plane
