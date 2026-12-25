module

public import HDHC.Proofs.Walk.FluxVariance.Main
public import HDHC.Proofs.Walk.FluxVariance.Mass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponents of the variance bound

Helpers for node (6.6): the real arithmetic of the near, far and main terms. -/

public section

namespace HDHC.W8

/-- The near starts: the exponent `6 d + 12` of (6.5) beats the volume. -/
theorem near_arith {K t b b0 c4 pN p2 δ' r0 card q B : ℝ} {d : ℕ} (hK : 1 ≤ K) (ht : 1 ≤ t)
    (hbb0 : b ≤ b0) (hb0 : 0 ≤ b0) (hδ' : δ' ≤ 1 / 8) (hr0 : r0 = (2 * K) ^ b * t ^ 3)
    (hcard0 : 0 ≤ card) (hcard : card ≤ (2 * r0 + 3) ^ d) (hq : 0 ≤ q) (hB : 0 ≤ B) :
    t⁻¹ * (q * ((d : ℝ) * r0 ^ 2)) * ((card * (2 * K) ^ c4) *
        √(((2 * K) ^ pN * t ^ (-(6 * (d : ℝ) + 12)) * B) * ((2 * K) ^ p2 * t ^ δ' * B))) ≤
      (2 * K) ^ ((d : ℝ) + 2 * b + (b0 + 3) * d + c4 + (pN + p2) / 2) * (q * B) := by
  have ht0 : 0 < t := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  have hr00 : 0 ≤ r0 := by rw [hr0]; positivity
  have hdK : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    exact h1.trans (pow_le_pow_left₀ (by norm_num) h2K2 _)
  have hr0le : r0 ≤ (2 * K) ^ b0 * t ^ 3 := by
    rw [hr0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1 hbb0)
      (by positivity)
  have hcard' : card ≤ (2 * K) ^ ((b0 + 3) * d) * t ^ (3 * d) := by
    refine hcard.trans ?_
    have h1 : 2 * r0 + 3 ≤ (2 * K) ^ (b0 + 3) * t ^ 3 := by
      have h3 : (1 : ℝ) ≤ (2 * K) ^ b0 * t ^ 3 :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K1 hb0) (one_le_pow₀ ht)
      have h5 : (8 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2K2 3)
      rw [Real.rpow_add h2K]
      have h6 : (2 * K) ^ b0 * t ^ 3 * 8 ≤ (2 * K) ^ b0 * t ^ 3 * (2 * K) ^ (3 : ℝ) :=
        mul_le_mul_of_nonneg_left h5 (le_trans zero_le_one h3)
      calc 2 * r0 + 3 ≤ (2 * K) ^ b0 * t ^ 3 * 8 := by linarith only [h3, hr0le]
        _ ≤ _ := h6.trans_eq (by ring)
    refine (pow_le_pow_left₀ (by linarith only [hr00]) h1 d).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast h2K.le, ← pow_mul]
  have hsq : √(((2 * K) ^ pN * t ^ (-(6 * (d : ℝ) + 12)) * B) * ((2 * K) ^ p2 * t ^ δ' * B)) =
      (2 * K) ^ ((pN + p2) / 2) * t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2) * B := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 : (2 * K) ^ ((pN + p2) / 2) * (2 * K) ^ ((pN + p2) / 2) =
        (2 * K) ^ pN * (2 * K) ^ p2 := by
      rw [← Real.rpow_add h2K, ← Real.rpow_add h2K]
      congr 1
      ring
    have h3 : t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2) * t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2) =
        t ^ (-(6 * (d : ℝ) + 12)) * t ^ δ' := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1
      ring
    linear_combination (-(B ^ 2 * (t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2) *
      t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2)))) * h1 -
      (B ^ 2 * ((2 * K) ^ pN * (2 * K) ^ p2)) * h3
  have hr02 : r0 ^ 2 = (2 * K) ^ (2 * b) * t ^ 6 := by
    rw [hr0, mul_pow, ← Real.rpow_mul_natCast h2K.le, ← pow_mul]
    congr 2
    push_cast
    ring
  have htpow : t⁻¹ * t ^ 6 * t ^ (3 * d) * t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2) ≤ 1 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast t 6, ← Real.rpow_natCast t (3 * d),
      ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    refine Real.rpow_le_one_of_one_le_of_nonpos ht ?_
    push_cast
    linarith only [hδ']
  have h1 : t⁻¹ * (q * ((d : ℝ) * r0 ^ 2)) * ((card * (2 * K) ^ c4) *
        √(((2 * K) ^ pN * t ^ (-(6 * (d : ℝ) + 12)) * B) * ((2 * K) ^ p2 * t ^ δ' * B))) ≤
      t⁻¹ * (q * ((2 * K) ^ (d : ℝ) * ((2 * K) ^ (2 * b) * t ^ 6))) *
        (((2 * K) ^ ((b0 + 3) * d) * t ^ (3 * d)) * (2 * K) ^ c4 *
          ((2 * K) ^ ((pN + p2) / 2) * t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2) * B)) := by
    rw [hsq, hr02]
    gcongr
  refine h1.trans ?_
  have h3 : (2 * K) ^ ((d : ℝ) + 2 * b + (b0 + 3) * d + c4 + (pN + p2) / 2) =
      (2 * K) ^ (d : ℝ) * (2 * K) ^ (2 * b) *
        (2 * K) ^ ((b0 + 3) * d) * (2 * K) ^ c4 * (2 * K) ^ ((pN + p2) / 2) := by
    rw [Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_add h2K]
  calc _ = (2 * K) ^ ((d : ℝ) + 2 * b + (b0 + 3) * d + c4 + (pN + p2) / 2) * (q * B) *
        (t⁻¹ * t ^ 6 * t ^ (3 * d) * t ^ ((-(6 * (d : ℝ) + 12) + δ') / 2)) := by
        rw [h3]; ring
    _ ≤ (2 * K) ^ ((d : ℝ) + 2 * b + (b0 + 3) * d + c4 + (pN + p2) / 2) * (q * B) * 1 :=
      mul_le_mul_of_nonneg_left htpow (by positivity)
    _ = _ := mul_one _

/-- The far starts: the moment `3 d + 3` of the range. -/
theorem far_arith {K t b c2 p2 δ' r0 cR Ld M0 q B : ℝ} {d : ℕ} (hK : 1 ≤ K) (ht : 1 ≤ t)
    (hδ' : δ' ≤ 1 / 8) (hr0 : r0 = (2 * K) ^ b * t ^ 3) (hcR : 0 ≤ cR) (hLd : 0 ≤ Ld)
    (hM0 : M0 = 2 * (d : ℝ) * cR * 2 ^ (3 * d + 3) * 3 ^ (2 * d) * Ld) (hq : 0 ≤ q)
    (hB : 0 ≤ B) :
    t⁻¹ * (2 * q * (d : ℝ) * cR * 2 ^ (3 * d + 3) * t ^ (3 * d + 3) * (r0 ^ (d + 1))⁻¹ *
        3 ^ (2 * d)) * (((2 * K) ^ p2 * t ^ δ' * B) * (Ld * (2 * K) ^ (c2 / 2))) ≤
      (2 * K) ^ (M0 - b * (d + 1) + p2 + c2 / 2) * (q * B) := by
  have ht0 : 0 < t := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
  have hr0d : r0 ^ (d + 1) = (2 * K) ^ (b * (d + 1)) * t ^ (3 * (d + 1)) := by
    rw [hr0, mul_pow, ← Real.rpow_mul_natCast h2K.le, ← pow_mul]
    push_cast
    rfl
  have htpow : t⁻¹ * t ^ (3 * d + 3) * (t ^ (3 * (d + 1)))⁻¹ * t ^ δ' ≤ 1 := by
    have h1 : t ^ (3 * (d + 1)) = t ^ (3 * d + 3) := by ring_nf
    rw [h1, mul_assoc t⁻¹, mul_inv_cancel₀ (pow_ne_zero _ ht0.ne'), mul_one,
      ← Real.rpow_neg_one, ← Real.rpow_add ht0]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith only [hδ'])
  have hM0K : M0 ≤ (2 * K) ^ M0 := le_two_mul_rpow_self hM00 hK
  have h3 : (2 * K) ^ (M0 - b * (d + 1) + p2 + c2 / 2) =
      (2 * K) ^ M0 * ((2 * K) ^ (b * (d + 1)))⁻¹ * (2 * K) ^ p2 * (2 * K) ^ (c2 / 2) := by
    rw [sub_eq_add_neg, Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_add h2K,
      Real.rpow_neg h2K.le]
  have h5 : t⁻¹ * (2 * q * (d : ℝ) * cR * 2 ^ (3 * d + 3) * t ^ (3 * d + 3) *
        (r0 ^ (d + 1))⁻¹ * 3 ^ (2 * d)) *
        (((2 * K) ^ p2 * t ^ δ' * B) * (Ld * (2 * K) ^ (c2 / 2))) =
      M0 * (((2 * K) ^ (b * (d + 1)))⁻¹ * (2 * K) ^ p2 * (2 * K) ^ (c2 / 2) * (q * B)) *
        (t⁻¹ * t ^ (3 * d + 3) * (t ^ (3 * (d + 1)))⁻¹ * t ^ δ') := by
    rw [hr0d, mul_inv, hM0]
    ring
  rw [h5, h3]
  refine (mul_le_mul_of_nonneg_left htpow (by positivity)).trans ?_
  rw [mul_one]
  refine (mul_le_mul_of_nonneg_right hM0K (by positivity)).trans_eq ?_
  ring

/-- `|p|² B` is at most the right side of (6.6). -/
theorem slope_arith {K t b ca U er q B Lp : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hUt : U ≤ t) (her : 0 ≤ er) (hq : 0 ≤ q) (hB : 0 ≤ B) (hLp : 0 < Lp)
    (hpe : q ≤ (2 * K) ^ ca * U * er) (hlow : (2 * K) ^ (-b) * √q / √U ≤ Lp) :
    q * B ≤ (2 * K) ^ (ca / 2 + b) * (t * B * Lp * √(U * er)) := by
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 ≤ U := by linarith
  have h1 : √q ≤ (2 * K) ^ (ca / 2) * √(U * er) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (mul_nonneg hU0 her),
      ← Real.rpow_mul_natCast h2K.le]
    refine hpe.trans_eq ?_
    rw [mul_assoc]
    congr 2
    push_cast
    ring
  have h3 : √q ≤ (2 * K) ^ b * t * Lp := by
    have hsU : 0 < √U := Real.sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ hsU, Real.rpow_neg h2K.le, inv_mul_le_iff₀ (by positivity)] at hlow
    have h5 : √U ≤ t := by
      refine le_trans ?_ hUt
      rw [Real.sqrt_le_left hU0]
      nlinarith only [hU]
    refine hlow.trans ?_
    rw [mul_assoc, mul_comm t]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hLp.le) (by positivity)
  have h6 : q ≤ ((2 * K) ^ (ca / 2) * √(U * er)) * ((2 * K) ^ b * t * Lp) := by
    conv_lhs => rw [← Real.mul_self_sqrt hq]
    exact mul_le_mul h1 h3 (Real.sqrt_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right h6 hB).trans_eq ?_
  rw [Real.rpow_add h2K]
  ring

/-- The sum of the near and far bounds. -/
theorem tail_arith {K e1 e2 e3 y X : ℝ} (hK : 1 ≤ K) (hy : 0 ≤ y)
    (hyX : y ≤ (2 * K) ^ e3 * X) :
    2 * ((2 * K) ^ e1 * y + (2 * K) ^ e2 * y) ≤ (2 * K) ^ (max e1 e2 + 2 + e3) * X := by
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h3 : 2 * ((2 * K) ^ e1 + (2 * K) ^ e2) ≤ (2 * K) ^ (max e1 e2 + 2) := by
    have h4 := Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left e1 e2)
    have h5 := Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right e1 e2)
    have h6 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith only [hK]
    rw [Real.rpow_add h2K]
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg h2K.le (max e1 e2))
    linarith only [h4, h5, h7]
  calc 2 * ((2 * K) ^ e1 * y + (2 * K) ^ e2 * y)
      = (2 * ((2 * K) ^ e1 + (2 * K) ^ e2)) * y := by ring
    _ ≤ (2 * K) ^ (max e1 e2 + 2) * ((2 * K) ^ e3 * X) :=
      mul_le_mul h3 hyX hy (Real.rpow_nonneg h2K.le _)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add h2K]

/-- The main term. -/
theorem main_arith {K t δ' p1 cW U er B Lp : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t) (hU : 0 ≤ U)
    (her : 0 ≤ er) (hB : 0 ≤ B) (hLp : 0 ≤ Lp) :
    t⁻¹ * (√(((2 * K) ^ p1 * (√t * t ^ δ') * Lp) ^ 2 *
          (2 * t * ((2 * K) ^ p1 * t ^ δ' * B))) *
        √((2 * K) ^ cW * t ^ δ' * (U * B * t ^ 2) * er)) ≤
      (2 * K) ^ (3 * p1 / 2 + cW / 2 + 1) * (t ^ δ') ^ 2 * (t * B * Lp * √(U * er)) := by
  have ht0 : 0 < t := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  set Pc : ℝ := (2 * K) ^ (p1 / 2) with hPc
  set Wc : ℝ := (2 * K) ^ (cW / 2) with hWc
  have hPc0 : 0 ≤ Pc := Real.rpow_nonneg h2K.le _
  have hWc0 : 0 ≤ Wc := Real.rpow_nonneg h2K.le _
  have hPc2 : (2 * K) ^ p1 = Pc ^ 2 := by
    rw [hPc, ← Real.rpow_mul_natCast h2K.le]
    congr 1
    push_cast
    ring
  have hWc2 : (2 * K) ^ cW = Wc ^ 2 := by
    rw [hWc, ← Real.rpow_mul_natCast h2K.le]
    congr 1
    push_cast
    ring
  rw [hPc2, hWc2,
    main_term_identity ht0 hPc0 (Real.rpow_nonneg ht0.le δ') hWc0 hLp hB hU her]
  have h9 : √2 * (Pc ^ 3 * Wc) ≤ (2 * K) ^ (3 * p1 / 2 + cW / 2 + 1) := by
    have h10 : √2 ≤ 2 * K := by
      refine le_trans ?_ h2K2
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h11 : (2 * K) ^ (3 * p1 / 2 + cW / 2 + 1) = (2 * K) * (Pc ^ 3 * Wc) := by
      have h12 : (2 * K) ^ (3 * p1 / 2) = Pc ^ 3 := by
        rw [hPc, ← Real.rpow_mul_natCast h2K.le]
        congr 1
        push_cast
        ring
      rw [Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_one, h12, ← hWc, mul_comm]
    rw [h11]
    exact mul_le_mul_of_nonneg_right h10 (mul_nonneg (pow_nonneg hPc0 _) hWc0)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (sq_nonneg _))
    (by positivity)

/-- The sum of the main term and the tail. -/
theorem final_arith {K t δ δ' cM cT V X : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t) (hδ : 0 < δ)
    (hδ' : δ' ≤ δ / 4) (hX : 0 ≤ X)
    (hV : V ≤ 2 * ((2 * K) ^ cM * (t ^ δ') ^ 2 * X) + (2 * K) ^ cT * X) :
    V ≤ (2 * K) ^ (max (cM + 1) cT + 1) * t ^ δ * X := by
  have ht0 : 0 < t := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  have htδ : (t ^ δ') ^ 2 ≤ t ^ δ := by
    rw [← Real.rpow_mul_natCast ht0.le]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    push_cast
    linarith only [hδ, hδ']
  have ht1 : 1 ≤ t ^ δ := Real.one_le_rpow ht hδ.le
  set mx : ℝ := max (cM + 1) cT with hmx
  have h1 : 2 * (2 * K) ^ cM ≤ (2 * K) ^ mx := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left (cM + 1) cT))
    rw [Real.rpow_add h2K, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left h2K2 (Real.rpow_nonneg h2K.le _)
  have h3 : (2 * K) ^ cT ≤ (2 * K) ^ mx :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _)
  have h5 : 2 * (2 * K) ^ mx ≤ (2 * K) ^ (mx + 1) := by
    rw [Real.rpow_add h2K, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left h2K2 (Real.rpow_nonneg h2K.le _)
  have h6 : 2 * ((2 * K) ^ cM * (t ^ δ') ^ 2 * X) ≤ (2 * K) ^ mx * t ^ δ * X := by
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul h1 htδ (sq_nonneg _)
      (Real.rpow_nonneg h2K.le _)) hX
    refine le_trans (le_of_eq ?_) h7
    ring
  have h8 : (2 * K) ^ cT * X ≤ (2 * K) ^ mx * t ^ δ * X :=
    mul_le_mul_of_nonneg_right
      (h3.trans (le_mul_of_one_le_right (Real.rpow_nonneg h2K.le _) ht1)) hX
  refine hV.trans ((add_le_add h6 h8).trans ?_)
  have h9 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (Real.rpow_nonneg ht0.le δ) hX)
  refine le_trans (le_of_eq ?_) (h9.trans_eq ?_)
  · ring
  · ring

/-- The box of the starts of (6.5) is admissible for `WalkProjection` with a larger `b`. -/
theorem box_arith {K t b b0 : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t) (hbb0 : b ≤ b0) (hb0 : 0 ≤ b0) :
    2 * ((2 * K) ^ b * t ^ 2) + 3 ≤ (2 * K * t) ^ (b0 + 5) := by
  have ht0 : 0 < t := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  set M : ℝ := (2 * K) ^ b0 with hMd
  have hM1 : 1 ≤ M := Real.one_le_rpow h2K1 hb0
  have hbM : (2 * K) ^ b ≤ M := Real.rpow_le_rpow_of_exponent_le h2K1 hbb0
  have h32 : (32 : ℝ) ≤ (2 * K) ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2K2 5)
  have ht2 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht
  have htb : t ^ 2 ≤ t ^ (b0 + 5) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith only [hb0])
  have h5 : (2 * K) ^ b * t ^ 2 ≤ M * t ^ 2 := mul_le_mul_of_nonneg_right hbM (by positivity)
  have h6 : 1 ≤ M * t ^ 2 := one_le_mul_of_one_le_of_one_le hM1 ht2
  rw [Real.mul_rpow h2K.le ht0.le, Real.rpow_add h2K, ← hMd]
  have h7 : M * 32 * t ^ 2 ≤ M * (2 * K) ^ (5 : ℝ) * t ^ (b0 + 5) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h32 (by linarith only [hM1])) htb (by positivity)
      (mul_nonneg (by linarith only [hM1]) (Real.rpow_nonneg h2K.le _))
  linarith only [h5, h6, h7]

end HDHC.W8
