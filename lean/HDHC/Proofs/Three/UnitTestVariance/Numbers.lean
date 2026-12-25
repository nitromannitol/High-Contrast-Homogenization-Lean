module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic of the variance of unit tests

Helpers for node AC18d(2). Here `P = 2K` and `T = (2KU)^M`.
-/

public section

namespace HDHC.H5

theorem le_two_mul_pow_ceil (A : ℝ) {P : ℝ} (hP : 2 ≤ P) : A ≤ P ^ (⌈A⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : ⌈A⌉₊ ≤ 2 ^ ⌈A⌉₊ := (Nat.lt_two_pow_self).le
  have h2 : ((⌈A⌉₊ : ℕ) : ℝ) ≤ 2 ^ ⌈A⌉₊ := by exact_mod_cast h1
  exact (Nat.le_ceil A).trans (h2.trans (pow_le_pow_left₀ zero_le_two hP _))

/-- The starts near the data. -/
theorem near_numbers {P T Cx Cm K1 w' w₀ D A1 : ℝ} {d : ℕ} (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hCm : 0 ≤ Cm) (hK1 : 0 ≤ K1) (hD0 : 0 ≤ D) (hDup : D ≤ 2 * T ^ K1)
    (hA1 : A1 = 5 ^ d * 9) (hw₀ : w₀ = 2 * (K1 * (d + 2) + w')) :
    (2 * D + 1) ^ d * (1 + D) ^ 2 * √(P ^ Cx * T ^ (-w₀)) ≤
      A1 * P ^ ((Cx + Cm) / 2) * T ^ (-w') := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hTK : 1 ≤ T ^ K1 := Real.one_le_rpow hT hK1
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  have h1 : 2 * D + 1 ≤ 5 * T ^ K1 := by linarith
  have h2 : 1 + D ≤ 3 * T ^ K1 := by linarith
  have h3 : √(P ^ Cx * T ^ (-w₀)) = P ^ (Cx / 2) * T ^ (-(w₀ / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hP0.le, ← Real.rpow_mul hT0.le]
    congr 2 <;> ring
  have h4 : (T ^ K1) ^ d * (T ^ K1) ^ 2 = T ^ (K1 * (d + 2)) := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    push_cast
    ring_nf
  have h5 : (2 * D + 1) ^ d * (1 + D) ^ 2 ≤ A1 * T ^ (K1 * (d + 2)) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 d)
      (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)).trans
      (le_of_eq ?_)
    rw [mul_pow, mul_pow, hA1, ← h4]
    ring
  rw [h3]
  refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
  have h6 : T ^ (K1 * (d + 2)) * T ^ (-(w₀ / 2)) = T ^ (-w') := by
    rw [← Real.rpow_add hT0, hw₀]
    congr 1
    ring
  have h7 : P ^ (Cx / 2) ≤ P ^ ((Cx + Cm) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have h8 : A1 * T ^ (K1 * (d + 2)) * (P ^ (Cx / 2) * T ^ (-(w₀ / 2))) =
      A1 * P ^ (Cx / 2) * (T ^ (K1 * (d + 2)) * T ^ (-(w₀ / 2))) := by ring
  rw [h8, h6]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hA10) (by positivity)

/-- The starts far from the data. -/
theorem far_numbers {P T Cx Cm K1 w' D cr M2 t L A2 : ℝ} {d mm : ℕ} (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hCx : 0 ≤ Cx) (hK1 : 2 ≤ K1) (hDlow : T ^ K1 ≤ D) (hcr : 0 ≤ cr) (hM2 : M2 = (P * T) ^ Cm)
    (ht : 0 ≤ t) (htT : t ≤ T) (hL : 0 ≤ L)
    (hA2 : A2 = √cr * 2 ^ (mm + 2 * d + 2) * 8 * 2 ^ (2 * d) * L)
    (hmm : 2 * (d : ℝ) + 2 + Cm / 2 + w' ≤ mm) :
    √(cr * (2 * M2)) * (2 * t) ^ (mm + 2 * d + 2) * (4 * 2 ^ (2 * d)) * (D ^ mm)⁻¹ * L ≤
      A2 * P ^ ((Cx + Cm) / 2) * T ^ (-w') := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hPT0 : 0 < P * T := by positivity
  have hD0 : 0 ≤ D := le_trans (by positivity) hDlow
  have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
  have h1 : √(cr * (2 * M2)) ≤ √cr * 2 * (P ^ (Cm / 2) * T ^ (Cm / 2)) := by
    have h2 : √M2 = P ^ (Cm / 2) * T ^ (Cm / 2) := by
      rw [hM2, Real.sqrt_eq_rpow, ← Real.rpow_mul hPT0.le, Real.mul_rpow hP0.le hT0.le]
      congr 2 <;> ring
    have h3 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    rw [Real.sqrt_mul hcr, Real.sqrt_mul zero_le_two, h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity))
      (Real.sqrt_nonneg _)
  have h4 : (2 * t) ^ (mm + 2 * d + 2) ≤
      2 ^ (mm + 2 * d + 2) * T ^ ((mm : ℝ) + 2 * d + 2) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ht htT _).trans_eq ?_)
      (by positivity)
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  have h5 : (D ^ mm)⁻¹ ≤ T ^ (-(K1 * mm)) := by
    rw [Real.rpow_neg hT0.le, Real.rpow_mul hT0.le, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hDlow _)
  have h6 : T ^ (Cm / 2) * T ^ ((mm : ℝ) + 2 * d + 2) * T ^ (-(K1 * mm)) ≤ T ^ (-w') := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    have h7 : 2 * (mm : ℝ) ≤ K1 * mm := mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg _)
    linarith
  have h8 : P ^ (Cm / 2) ≤ P ^ ((Cx + Cm) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have h9 : √(cr * (2 * M2)) * (2 * t) ^ (mm + 2 * d + 2) * (4 * 2 ^ (2 * d)) * (D ^ mm)⁻¹ * L ≤
      √cr * 2 * (P ^ (Cm / 2) * T ^ (Cm / 2)) *
        (2 ^ (mm + 2 * d + 2) * T ^ ((mm : ℝ) + 2 * d + 2)) * (4 * 2 ^ (2 * d)) *
        T ^ (-(K1 * mm)) * L := by
    have h10 := mul_le_mul h1 h4 (by positivity) (by positivity)
    have h11 := mul_le_mul_of_nonneg_right h10 (show (0 : ℝ) ≤ 4 * 2 ^ (2 * d) by positivity)
    have h12 := mul_le_mul h11 h5 (inv_nonneg.2 (pow_nonneg hD0 _)) (by positivity)
    exact mul_le_mul_of_nonneg_right h12 hL
  refine h9.trans ?_
  have h13 : √cr * 2 * (P ^ (Cm / 2) * T ^ (Cm / 2)) *
        (2 ^ (mm + 2 * d + 2) * T ^ ((mm : ℝ) + 2 * d + 2)) * (4 * 2 ^ (2 * d)) *
        T ^ (-(K1 * mm)) * L =
      A2 * P ^ (Cm / 2) *
        (T ^ (Cm / 2) * T ^ ((mm : ℝ) + 2 * d + 2) * T ^ (-(K1 * mm))) := by
    rw [hA2]
    ring
  rw [h13]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h8 hA20) h6 (by positivity) (by positivity)

/-- The second factor. -/
theorem second_numbers {P T U t κ es et Vl H Cb CL Cm C8 Cx w' X1 Cδ : ℝ} {d : ℕ} {A1 A2 A3 : ℝ}
    (hP : 1 ≤ P) (hT : 1 ≤ T) (hU : 0 < U) (hUT : U ≤ T) (ht : 1 ≤ t) (hκ : κ = P ^ Cb)
    (hes : 0 ≤ es) (het : 0 ≤ et) (hVl : 0 < Vl) (hH : 1 ≤ H) (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hCm : 0 ≤ Cm) (hC8 : 0 ≤ C8) (hCx : 0 ≤ Cx) (hw' : w' = Cm / 4 + 2 * C8 + 1)
    (hX1 : X1 = 2 * Cb + CL + Cm + 2 * C8 + Cx) (hCδ : 1 ≤ Cδ) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hA3 : A3 = (2 * d + 2) ^ 2 + 16 * d ^ 2 * (A1 + A2)) :
    es * U * ((2 * d + 2) * κ * (Cδ * √(t / U))) ^ 2 * (P ^ CL * Cδ * (Vl⁻¹ * H ^ 2) * et) +
        κ * (es * U) * (2 * d) ^ 2 *
          (((P * T) ^ Cm) ^ (1 / 4 : ℝ) * (4 * (P * T) ^ (2 * C8) * (et * Vl⁻¹))) *
          ((A1 + A2) * P ^ ((Cx + Cm) / 2) * T ^ (-w')) ≤
      A3 * P ^ X1 * Cδ ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2) := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hPT0 : 0 < P * T := by positivity
  have ht0 : 0 ≤ t := by linarith
  have hA12 : 0 ≤ A1 + A2 := add_nonneg hA1 hA2
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hsq : √(t / U) ^ 2 = t / U := Real.sq_sqrt (div_nonneg ht0 hU.le)
  have h1 : es * U * ((2 * d + 2) * κ * (Cδ * √(t / U))) ^ 2 *
        (P ^ CL * Cδ * (Vl⁻¹ * H ^ 2) * et) =
      (2 * d + 2) ^ 2 * (κ ^ 2 * P ^ CL) * Cδ ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2) := by
    have h2 : es * U * ((2 * d + 2) * κ * (Cδ * √(t / U))) ^ 2 =
        es * t * (2 * d + 2) ^ 2 * κ ^ 2 * Cδ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hsq]
      field_simp
    rw [h2]
    ring
  have h3 : κ ^ 2 * P ^ CL ≤ P ^ X1 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le, ← Real.rpow_add hP0]
    refine Real.rpow_le_rpow_of_exponent_le hP ?_
    rw [hX1]
    push_cast
    linarith
  have h5 : ((P * T) ^ Cm) ^ (1 / 4 : ℝ) = P ^ (Cm / 4) * T ^ (Cm / 4) := by
    rw [← Real.rpow_mul hPT0.le, Real.mul_rpow hP0.le hT0.le]
    congr 2 <;> ring
  have h6 : (P * T) ^ (2 * C8) = P ^ (2 * C8) * T ^ (2 * C8) := Real.mul_rpow hP0.le hT0.le
  have h7 : κ * (es * U) * (2 * d) ^ 2 *
        (((P * T) ^ Cm) ^ (1 / 4 : ℝ) * (4 * (P * T) ^ (2 * C8) * (et * Vl⁻¹))) *
        ((A1 + A2) * P ^ ((Cx + Cm) / 2) * T ^ (-w')) =
      16 * d ^ 2 * (A1 + A2) *
        (κ * P ^ (Cm / 4) * P ^ (2 * C8) * P ^ ((Cx + Cm) / 2)) *
        (U * (T ^ (Cm / 4) * T ^ (2 * C8) * T ^ (-w'))) * (es * et * Vl⁻¹) := by
    rw [h5, h6]
    ring
  have h8 : κ * P ^ (Cm / 4) * P ^ (2 * C8) * P ^ ((Cx + Cm) / 2) ≤ P ^ X1 := by
    rw [hκ, ← Real.rpow_add hP0, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
    refine Real.rpow_le_rpow_of_exponent_le hP ?_
    rw [hX1]
    linarith
  have h9 : U * (T ^ (Cm / 4) * T ^ (2 * C8) * T ^ (-w')) ≤ 1 := by
    have h10 : T ^ (Cm / 4) * T ^ (2 * C8) * T ^ (-w') = T⁻¹ := by
      rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_neg_one, hw']
      congr 1
      ring
    rw [h10, ← div_eq_mul_inv, div_le_one hT0]
    exact hUT
  have h12 : es * et * Vl⁻¹ ≤ Cδ ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2) := by
    have h13 : 1 ≤ Cδ ^ 3 * (t * H ^ 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCδ)
        (one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hH))
    have h14 := le_mul_of_one_le_left (show 0 ≤ es * et * Vl⁻¹ by positivity) h13
    refine h14.trans_eq ?_
    ring
  have h15 : 16 * d ^ 2 * (A1 + A2) *
        (κ * P ^ (Cm / 4) * P ^ (2 * C8) * P ^ ((Cx + Cm) / 2)) *
        (U * (T ^ (Cm / 4) * T ^ (2 * C8) * T ^ (-w'))) * (es * et * Vl⁻¹) ≤
      16 * d ^ 2 * (A1 + A2) * P ^ X1 * 1 *
        (Cδ ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2)) := by
    have h16 := mul_le_mul_of_nonneg_left h8
      (show (0 : ℝ) ≤ 16 * d ^ 2 * (A1 + A2) by positivity)
    have h17 := mul_le_mul h16 h9 (by positivity) (by positivity)
    exact mul_le_mul h17 h12 (by positivity) (by positivity)
  have h18 : (2 * d + 2) ^ 2 * (κ ^ 2 * P ^ CL) * Cδ ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2) ≤
      (2 * d + 2) ^ 2 * P ^ X1 * Cδ ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2) := by
    have h19 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (2 * d + 2) ^ 2 by positivity)
    have h20 := mul_le_mul_of_nonneg_right h19 (show (0 : ℝ) ≤ Cδ ^ 3 by positivity)
    exact mul_le_mul_of_nonneg_right h20 (by positivity)
  rw [h1, h7]
  refine (add_le_add h18 h15).trans_eq ?_
  rw [hA3]
  ring

/-- The conclusion. -/
theorem final_numbers {P T t δ δ' es et Vl H X1 Cc A3 V Y : ℝ} (hP : 2 ≤ P) (hT : 1 ≤ T)
    (ht : 0 < t) (hes : 0 ≤ es) (het : 0 ≤ et) (hVl : 0 < Vl) (hH : 0 ≤ H)
    (hδ : 4 * δ' ≤ 2 * δ) (hY : Y ≤ A3 * P ^ X1 * (T ^ δ') ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2))
    (hV : V ^ 2 ≤ (t⁻¹) ^ 2 * ((2 * t * (P ^ Cc * T ^ δ') * Vl⁻¹) * Y)) :
    V ≤ P ^ ((X1 + Cc) / 2 + (⌈2 * A3⌉₊ : ℝ)) * T ^ δ * (H * Vl⁻¹) * √(es * et) := by
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hT0 : 0 < T := by linarith
  set R : ℝ := P ^ ((X1 + Cc) / 2 + (⌈2 * A3⌉₊ : ℝ)) * T ^ δ * (H * Vl⁻¹) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have h1 : V ^ 2 ≤ 2 * A3 * P ^ (X1 + Cc) * (T ^ δ') ^ 4 * (H * Vl⁻¹) ^ 2 * (es * et) := by
    have h2 := mul_le_mul_of_nonneg_left hY
      (show 0 ≤ (t⁻¹) ^ 2 * (2 * t * (P ^ Cc * T ^ δ') * Vl⁻¹) by positivity)
    rw [← mul_assoc] at hV
    refine hV.trans (h2.trans_eq ?_)
    rw [Real.rpow_add hP0]
    field_simp
  have h3 : 2 * A3 ≤ (P ^ (⌈2 * A3⌉₊ : ℝ)) ^ 2 :=
    (le_two_mul_pow_ceil (2 * A3) hP).trans
      (le_self_pow₀ (Real.one_le_rpow hP1 (Nat.cast_nonneg _)) two_ne_zero)
  have h5 : P ^ (X1 + Cc) = (P ^ ((X1 + Cc) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    congr 1
    push_cast
    ring
  have h6 : (T ^ δ') ^ 4 ≤ (T ^ δ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le,
      ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    push_cast
    linarith
  have h7 : V ^ 2 ≤ (R * √(es * et)) ^ 2 := by
    refine h1.trans ?_
    have h8 : (R * √(es * et)) ^ 2 = (P ^ (⌈2 * A3⌉₊ : ℝ)) ^ 2 * (P ^ ((X1 + Cc) / 2)) ^ 2 *
        (T ^ δ) ^ 2 * (H * Vl⁻¹) ^ 2 * (es * et) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hes het), hR, Real.rpow_add hP0]
      ring
    rw [h8, h5]
    have h9 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (P ^ ((X1 + Cc) / 2)))
    have h10 := mul_le_mul h9 h6 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 (sq_nonneg _))
      (mul_nonneg hes het)
  exact le_of_sq_le_sq h7 (mul_nonneg hR0 (Real.sqrt_nonneg _))

end HDHC.H5
