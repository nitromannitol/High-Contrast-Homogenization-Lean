import HDHCPlane.Statements.Iteration.FourthMoment
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Lemma `l:interp`: proof of `FourthMoment.Stmt`

Hölder's inequality with `λ = 2 / (n - 2)`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S26, `l:interp`. -/
theorem FourthMoment.proof : FourthMoment.Stmt := by
  intro Ω _ P f κ α A B ϱ hf hκ hκ' h₁ h₂ hA hB hϱ hf2 hfn
  set n : ℕ := 2 + ⌈3 / κ⌉₊ with hn
  have hc : 3 / κ ≤ (⌈3 / κ⌉₊ : ℝ) := Nat.le_ceil _
  set k : ℝ := (⌈3 / κ⌉₊ : ℝ) with hk
  have h12 : 12 ≤ 3 / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hk0 : 0 < k := by linarith
  have hnk : (n : ℝ) = 2 + k := by
    rw [hn]
    push_cast
    rfl
  set l : ℝ := 2 / k with hl
  have hl0 : 0 < l := by positivity
  have hkl : k * l = 2 := by
    rw [hl]
    field_simp
  have hlk : 3 * l ≤ 2 * κ := by
    have h3 : 3 ≤ k * κ := by rwa [div_le_iff₀ hκ] at hc
    rw [hl, ← mul_div_assoc, div_le_iff₀ hk0]
    nlinarith
  have hl1 : l ≤ 1 / 6 := by linarith
  have hϱ0 : 0 < ϱ := one_pos.trans_le hϱ
  have mg : AEMeasurable (fun a => ‖f a‖ₑ) P := hf.enorm
  have H := ENNReal.lintegral_mul_norm_pow_le (μ := P) (f := fun a => ‖f a‖ₑ ^ (2 : ℝ))
    (g := fun a => ‖f a‖ₑ ^ (n : ℝ)) (mg.pow_const _) (mg.pow_const _) (p := 1 - l) (q := l)
    (by linarith) hl0.le (by ring)
  have e4 : ∀ a, ENNReal.ofReal (f a ^ 4) =
      (‖f a‖ₑ ^ (2 : ℝ)) ^ (1 - l) * (‖f a‖ₑ ^ (n : ℝ)) ^ l := by
    intro a
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by nlinarith) (by positivity)]
    have : 2 * (1 - l) + (n : ℝ) * l = (4 : ℕ) := by
      rw [hnk]
      push_cast
      linarith
    rw [this, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1
    rw [show f a ^ 4 = (f a ^ 2) ^ 2 by ring, ← sq_abs (f a)]
    ring
  have i2 : ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (A * ϱ ^ (-α)) ^ (2 : ℝ) := by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := P) (p := 2) (by norm_num) hf
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
    rw [← this]
    exact ENNReal.rpow_le_rpow hf2 (by norm_num)
  have iN : ∫⁻ a, ‖f a‖ₑ ^ (n : ℝ) ∂P ≤ ENNReal.ofReal (B * ϱ ^ (-κ)) ^ (n : ℝ) := by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := P) (p := (n : NNReal))
      (by rw [hn]; positivity) hf
    simp only [NNReal.coe_natCast, ENNReal.coe_natCast] at this
    rw [← this]
    exact ENNReal.rpow_le_rpow hfn (by positivity)
  simp only [e4]
  refine H.trans ?_
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have pA : 0 < A * ϱ ^ (-α) := by positivity
  have pB : 0 < B * ϱ ^ (-κ) := by positivity
  calc _ ≤ (ENNReal.ofReal (A * ϱ ^ (-α)) ^ (2 : ℝ)) ^ (1 - l) *
        (ENNReal.ofReal (B * ϱ ^ (-κ)) ^ (n : ℝ)) ^ l := by
        gcongr
        linarith
    _ = ENNReal.ofReal ((A * ϱ ^ (-α)) ^ (2 * (1 - l)) * (B * ϱ ^ (-κ)) ^ ((n : ℝ) * l)) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos pA,
          ENNReal.ofReal_rpow_of_pos pB, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hnl : (n : ℝ) * l = 2 + 2 * l := by
          rw [hnk]
          linarith
        rw [hnl, Real.mul_rpow hA0.le (by positivity), Real.mul_rpow hB0.le (by positivity),
          ← Real.rpow_mul hϱ0.le, ← Real.rpow_mul hϱ0.le]
        have a1 : A ^ (2 * (1 - l)) ≤ A ^ 2 := by
          rw [← Real.rpow_natCast A 2]
          exact Real.rpow_le_rpow_of_exponent_le hA (by push_cast; linarith)
        have b1 : B ^ (2 + 2 * l) ≤ B ^ 4 := by
          rw [← Real.rpow_natCast B 4]
          exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith)
        have r1 : ϱ ^ (-α * (2 * (1 - l))) * ϱ ^ (-κ * (2 + 2 * l)) ≤ ϱ ^ (-2 * α - κ) := by
          rw [← Real.rpow_add hϱ0]
          refine Real.rpow_le_rpow_of_exponent_le hϱ ?_
          have : α * l ≤ 3 / 5 * l := by gcongr
          nlinarith [mul_pos hκ hl0]
        calc _ = A ^ (2 * (1 - l)) * B ^ (2 + 2 * l) *
              (ϱ ^ (-α * (2 * (1 - l))) * ϱ ^ (-κ * (2 + 2 * l))) := by ring
          _ ≤ _ := by gcongr

end HDHC.Plane
