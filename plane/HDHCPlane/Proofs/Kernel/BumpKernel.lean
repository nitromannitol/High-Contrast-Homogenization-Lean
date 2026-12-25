import HDHCPlane.Statements.Kernel.BumpKernel
import HDHCPlane.Proofs.Kernel.BumpKernel.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The bumps `β_r`: proof of `BumpKernel.Stmt`

The constant is `12`.
-/

open MeasureTheory

namespace HDHC.Plane

namespace P7

variable {q : Mat 2} {Λ r : ℝ}

theorem bump_le (h : IsShape q Λ) (hr : 0 < r) (x : Vec 2) : bump q r x ≤ 4 / r ^ 2 := by
  have hd := one_le_det h
  have hmax : max 0 (1 - gaugeSq q x / r ^ 2) ^ 3 ≤ 1 := by
    refine pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_)
    have := div_nonneg (gaugeSq_nonneg q x) (sq_nonneg r)
    linarith
  have hc : 4 / (Real.pi * r ^ 2 * q.det) ≤ 4 / r ^ 2 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have h1 : 1 * r ^ 2 * 1 ≤ Real.pi * r ^ 2 * q.det := by
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      gcongr
    linarith
  have hd0 : 0 < q.det := det_pos' h
  refine le_trans (mul_le_of_le_one_right ?_ hmax) hc
  exact div_nonneg (by norm_num) (by positivity)

theorem intNorm_bump_le (h : IsShape q Λ) (hr : 0 < r) :
    intNorm Set.univ (bump q r) ≤ 2 * r⁻¹ := by
  have hle : ∫ x, bump q r x ^ 2 ≤ (2 * r⁻¹) ^ 2 := by
    have h1 : ∀ x, bump q r x ^ 2 ≤ 4 / r ^ 2 * bump q r x := fun x => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (bump_le h hr x) (bump_nonneg h r x)
    have hi := (integrable_bump h hr).const_mul (4 / r ^ 2)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hi (ae_of_all _ h1)).trans
      (le_of_eq ?_)
    rw [integral_const_mul, integral_bump h hr, mul_pow, inv_pow]
    ring
  rw [intNorm, setIntegral_univ]
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq ?_))
  positivity

theorem vecLen_grad_bump_le (h : IsShape q Λ) (hr : 0 < r) (x : Vec 2) :
    vecLen (grad (bump q r) x) ≤ 8 * (r ^ 3)⁻¹ := by
  have hd := one_le_det h
  have hd0 := det_pos' h
  have hb : vecNormSq (grad (bump q r) x) ≤ (8 * (r ^ 3)⁻¹) ^ 2 := by
    refine (vecNormSq_grad_bump_le h r x).trans ?_
    rcases le_or_gt (r ^ 2) (gaugeSq q x) with hx | hx
    · have : 1 - gaugeSq q x / r ^ 2 ≤ 0 := by
        rw [sub_nonpos, one_le_div (by positivity)]; exact hx
      rw [max_eq_left this, zero_pow (by norm_num), mul_zero, zero_mul]
      positivity
    have hmax : max 0 (1 - gaugeSq q x / r ^ 2) ^ 4 ≤ 1 := by
      refine pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_)
      have := div_nonneg (gaugeSq_nonneg q x) (sq_nonneg r)
      linarith
    have hc : 24 / (Real.pi * r ^ 4 * q.det) ≤ 8 / r ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 3 * r ^ 4 * 1 ≤ Real.pi * r ^ 4 * q.det := by
        have := Real.pi_gt_three.le
        gcongr
      nlinarith [h1]
    have hc0 : 0 ≤ 24 / (Real.pi * r ^ 4 * q.det) := div_nonneg (by norm_num) (by positivity)
    calc (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * max 0 (1 - gaugeSq q x / r ^ 2) ^ 4 * gaugeSq q x
        ≤ (8 / r ^ 4) ^ 2 * 1 * r ^ 2 := by
          refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hc0 hc 2) hmax
            (pow_nonneg (le_max_left _ _) _) (sq_nonneg _)) hx.le (gaugeSq_nonneg _ _) ?_
          positivity
      _ = (8 * (r ^ 3)⁻¹) ^ 2 := by
          have := hr.ne'
          field_simp
  rw [vecLen]
  refine (Real.sqrt_le_sqrt hb).trans (le_of_eq (Real.sqrt_sq ?_))
  positivity

/-- `|∇β_r|² ≤ (144 / r⁴) β_r`. -/
theorem vecNormSq_grad_bump_le_bump (h : IsShape q Λ) (hr : 0 < r) (x : Vec 2) :
    vecNormSq (grad (bump q r) x) ≤ 144 / r ^ 4 * bump q r x := by
  have hd := one_le_det h
  have hd0 := det_pos' h
  refine (vecNormSq_grad_bump_le h r x).trans ?_
  have hR : 0 ≤ 144 / r ^ 4 * bump q r x :=
    mul_nonneg (by positivity) (bump_nonneg h r x)
  rcases le_or_gt (r ^ 2) (gaugeSq q x) with hx | hx
  · have : 1 - gaugeSq q x / r ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (by positivity)]; exact hx
    rw [max_eq_left this, zero_pow (by norm_num), mul_zero, zero_mul]
    exact hR
  set m := max 0 (1 - gaugeSq q x / r ^ 2) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : m ≤ 1 := by
    refine max_le zero_le_one ?_
    have := div_nonneg (gaugeSq_nonneg q x) (sq_nonneg r)
    linarith
  have h4 : m ^ 4 ≤ m ^ 3 := pow_le_pow_of_le_one hm0 hm1 (by norm_num)
  have e : 144 / r ^ 4 * bump q r x = 576 / (Real.pi * r ^ 6 * q.det) * m ^ 3 := by
    rw [bump, ← hm]
    have := Real.pi_ne_zero
    have := hr.ne'
    have := hd0.ne'
    field_simp
    ring
  have hc : (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * r ^ 2 ≤ 576 / (Real.pi * r ^ 6 * q.det) := by
    have e2 : (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * r ^ 2 =
        576 / (Real.pi * r ^ 6 * q.det) * (Real.pi * q.det)⁻¹ := by
      have := Real.pi_ne_zero
      have := hr.ne'
      have := hd0.ne'
      field_simp
      ring
    rw [e2]
    refine mul_le_of_le_one_right (div_nonneg (by norm_num) (by positivity))
      (inv_le_one_of_one_le₀ ?_)
    have h1 : (1 : ℝ) * 1 ≤ Real.pi * q.det := by
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      gcongr
    linarith
  rw [e]
  calc (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * m ^ 4 * gaugeSq q x
      ≤ (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * m ^ 3 * r ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) hx.le (gaugeSq_nonneg _ _)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hm0 _))
    _ = (24 / (Real.pi * r ^ 4 * q.det)) ^ 2 * r ^ 2 * m ^ 3 := by ring
    _ ≤ 576 / (Real.pi * r ^ 6 * q.det) * m ^ 3 :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hm0 _)

theorem intNormVec_grad_bump_le (h : IsShape q Λ) (hr : 0 < r) :
    intNormVec Set.univ (grad (bump q r)) ≤ 12 * (r ^ 2)⁻¹ := by
  have hle : ∫ x, vecNormSq (grad (bump q r) x) ≤ (12 * (r ^ 2)⁻¹) ^ 2 := by
    have hi := (integrable_bump h hr).const_mul (144 / r ^ 4)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => vecNormSq_nonneg' _) hi
      (ae_of_all _ (vecNormSq_grad_bump_le_bump h hr))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_bump h hr, mul_pow, inv_pow]
    ring
  rw [intNormVec, setIntegral_univ]
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq ?_))
  positivity

end P7

open P7 in
/-- S15, the bumps. -/
theorem BumpKernel.proof : BumpKernel.Stmt := by
  refine ⟨12, by norm_num, fun Λ q h r hr => ⟨contDiff_bump q r, bump_nonneg h r, bump_neg q r,
    fun x hx => bump_eq_zero hr ?_, integral_bump h hr, ?_, intNormVec_grad_bump_le h hr,
    fun x => ?_⟩⟩
  · simpa [ellipse] using hx
  · exact (intNorm_bump_le h hr).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 hr.le))
  · exact (vecLen_grad_bump_le h hr x).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end HDHC.Plane
