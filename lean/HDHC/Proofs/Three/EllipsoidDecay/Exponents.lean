module

public import HDHC.Proofs.Walk.IterationLimit.Constant

/-!
# The powers in (OSC) and (VAR) of the first time

Helpers for `EllipsoidDecay.Stmt`: the powers of `2^j`, `U` and `2K` in the bounds of the
oscillation and of the two variance bounds. `B` stands for `2K`, `v` for the volume of the unit
ball, `R = S_U` and `l = R U^{7κ/16} 2^{ej}`.
-/

public section

namespace HDHC.EllDecay

variable {B U R κ e s s' δ b T₀ t l : ℝ} {j : ℕ}

private theorem two_rpow_mul_natCast (x : ℝ) (j : ℕ) : ((2 : ℝ) ^ j) ^ x = 2 ^ (x * j) := by
  rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, mul_comm]

/-- `(2^j T₀)^δ ≤ 2^{δj} B^{bδ} U^{bδ}`. -/
private theorem time_rpow_le (hB : 1 ≤ B) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hT0 : 0 ≤ T₀)
    (hTb : T₀ ≤ B ^ b * U ^ b) :
    ((2 : ℝ) ^ j * T₀) ^ δ ≤ 2 ^ (δ * j) * (B ^ (b * δ) * U ^ (b * δ)) := by
  have hB0 : 0 ≤ B := by linarith
  have hU0 : 0 ≤ U := by linarith
  rw [Real.mul_rpow (by positivity) hT0, two_rpow_mul_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.rpow_le_rpow hT0 hTb hδ).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg hU0 _), ← Real.rpow_mul hB0,
    ← Real.rpow_mul hU0]

/-- (OSC): `T_j^δ U l² 2^{-sj} / T_j ≤ B^{bδ} U^{-κ/16} 2^{-s'j}`. -/
theorem osc_power (hB : 1 ≤ B) (hU : 1 ≤ U) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hT : U * R ^ 2 * U ^ κ ≤ T₀) (hTb : T₀ ≤ B ^ b * U ^ b)
    (hbδ : b * δ ≤ κ / 16) (ha : δ + 2 * e - 1 - s ≤ -s') :
    ((2 : ℝ) ^ j * T₀) ^ δ * (U * (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 * 2 ^ (-(s * j)) /
        (2 ^ j * T₀)) ≤
      B ^ (b * δ) * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) := by
  have hB0 : 0 ≤ B := by linarith
  have hU0 : 0 < U := by linarith
  have hT0 : 0 < T₀ := lt_of_lt_of_le (by positivity) hT
  set X := U * R ^ 2 * U ^ κ with hX
  have hX0 : 0 < X := by positivity
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hsq : (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 =
      R ^ 2 * U ^ (7 * κ / 8) * 2 ^ (2 * e * j) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (U ^ (7 * κ / 16)),
      ← Real.rpow_natCast ((2 : ℝ) ^ (e * j)), ← Real.rpow_mul hU0.le,
      ← Real.rpow_mul zero_le_two]
    congr 2
    · congr 1
      push_cast
      ring
    · push_cast
      ring
  have hfrac : U * (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 * 2 ^ (-(s * j)) / (2 ^ j * T₀) ≤
      U ^ (-(κ / 8)) * 2 ^ ((2 * e - 1 - s) * j) := by
    have h1 : U * (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 * 2 ^ (-(s * j)) =
        (U ^ (-(κ / 8)) * 2 ^ ((2 * e - 1 - s) * j)) * (2 ^ j * X) := by
      have e1 : U ^ (7 * κ / 8) = U ^ (-(κ / 8)) * U ^ κ := by
        rw [← Real.rpow_add hU0]
        congr 1
        ring
      have e2 : (2 : ℝ) ^ (2 * e * j) * 2 ^ (-(s * j)) =
          2 ^ ((2 * e - 1 - s) * j) * 2 ^ j := by
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
      rw [hsq, hX, e1]
      linear_combination (U * R ^ 2 * (U ^ (-(κ / 8)) * U ^ κ)) * e2
    rw [h1, div_le_iff₀ (mul_pos h2 hT0)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT h2.le) (by positivity)
  refine (mul_le_mul (time_rpow_le hB hU hδ hT0.le hTb) hfrac (by positivity)
    (by positivity)).trans ?_
  have e3 : U ^ (b * δ) * U ^ (-(κ / 8)) ≤ U ^ (-(κ / 16)) := by
    rw [← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have e4 : (2 : ℝ) ^ (δ * j) * 2 ^ ((2 * e - 1 - s) * j) ≤ 2 ^ (-(s' * j)) := by
    rw [← Real.rpow_add two_pos, ← neg_mul]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)
    linear_combination this
  calc 2 ^ (δ * j) * (B ^ (b * δ) * U ^ (b * δ)) * (U ^ (-(κ / 8)) * 2 ^ ((2 * e - 1 - s) * j))
      = B ^ (b * δ) * (U ^ (b * δ) * U ^ (-(κ / 8))) *
          (2 ^ (δ * j) * 2 ^ ((2 * e - 1 - s) * j)) := by ring
    _ ≤ B ^ (b * δ) * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e3 (by positivity)) e4 (by positivity)
          (by positivity)

/-- `t' R^d / (l^d U R²) ≤ 2 U^{κ - 7κd/16} 2^{(1 - ed) j}` for `t' = 2^j T₀`. -/
private theorem ratio_le {d : ℕ} (hU : 1 ≤ U) (hR : 0 < R)
    (hT' : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) :
    (2 : ℝ) ^ j * T₀ * R ^ d / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * (U * R ^ 2)) ≤
      2 * U ^ (κ - 7 * κ * d / 16) * 2 ^ ((1 - e * d) * j) := by
  have hU0 : 0 < U := by linarith
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hpow : (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d =
      R ^ d * U ^ (7 * κ * d / 16) * 2 ^ (e * d * j) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (U ^ (7 * κ / 16)),
      ← Real.rpow_natCast ((2 : ℝ) ^ (e * j)), ← Real.rpow_mul hU0.le,
      ← Real.rpow_mul zero_le_two]
    congr 2
    · congr 1
      ring
    · ring
  have e1 : U ^ (κ - 7 * κ * d / 16) * U ^ (7 * κ * d / 16) = U ^ κ := by
    rw [← Real.rpow_add hU0]
    congr 1
    ring
  have e2 : (2 : ℝ) ^ ((1 - e * d) * j) * 2 ^ (e * d * j) = 2 ^ j := by
    rw [← Real.rpow_natCast 2 j, ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [hpow, div_le_iff₀ (by positivity)]
  have h3 : 2 * U ^ (κ - 7 * κ * d / 16) * 2 ^ ((1 - e * d) * j) *
      (R ^ d * U ^ (7 * κ * d / 16) * 2 ^ (e * d * j) * (U * R ^ 2)) =
      2 ^ j * (2 * (U * R ^ 2 * U ^ κ)) * R ^ d := by
    linear_combination (2 * R ^ d * U * R ^ 2 *
        (2 ^ ((1 - e * d) * j) * 2 ^ (e * d * j))) * e1 +
      (2 * R ^ d * U * R ^ 2 * U ^ κ) * e2
  rw [h3]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' h2.le) (by positivity)

/-- (VAR) for `t ≤ (2KU)^P`, by the variance bound at finite time: `Q` is `(2KU)^{Pδ''}`. -/
theorem var_power_short {d : ℕ} (hd : 3 ≤ d) (hB : 1 ≤ B) (hU : 1 ≤ U) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hT' : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) {P δ' : ℝ}
    (hPδ : P * δ' ≤ κ / 16) (ha : 1 - e * d ≤ -s') :
    (B * U) ^ (P * δ') *
        (2 ^ j * T₀ * R ^ d / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * (U * R ^ 2))) ≤
      2 * B ^ (P * δ') * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) := by
  have hB0 : 0 ≤ B := by linarith
  have hU0 : 0 < U := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left (ratio_le hU hR hT')
    (Real.rpow_nonneg (by positivity) _)).trans ?_
  have e3 : U ^ (P * δ') * U ^ (κ - 7 * κ * d / 16) ≤ U ^ (-(κ / 16)) := by
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    have := mul_le_mul_of_nonneg_left hd3 hκ
    linarith
  have e4 : (2 : ℝ) ^ ((1 - e * d) * j) ≤ 2 ^ (-(s' * j)) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  rw [Real.mul_rpow hB0 hU0.le]
  calc B ^ (P * δ') * U ^ (P * δ') * (2 * U ^ (κ - 7 * κ * d / 16) * 2 ^ ((1 - e * d) * j))
      = 2 * B ^ (P * δ') * (U ^ (P * δ') * U ^ (κ - 7 * κ * d / 16)) *
          2 ^ ((1 - e * d) * j) := by ring
    _ ≤ 2 * B ^ (P * δ') * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e3 (by positivity)) e4 (by positivity)
          (by positivity)

/-- (VAR) for `t > (2KU)^P`, by (6.4): the factor `√U T_* / V_S ≤ U^{3/2}` is paid by `2^{δj}`. -/
theorem var_power_long {d : ℕ} (hd : 3 ≤ d) (hB : 1 ≤ B) (hU : 1 ≤ U) (hR : 1 ≤ R)
    (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hT : U * R ^ 2 * U ^ κ ≤ T₀)
    (hT' : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) (hTb : T₀ ≤ B ^ b * U ^ b) {P : ℝ}
    (hP : 3 / 2 ≤ (P - b) * δ) (ht : (B * U) ^ P < t) (ht' : t ≤ 2 ^ j * T₀)
    (hbδ : b * δ ≤ κ / 16) (ha : 2 * δ + 1 - e * d ≤ -s') :
    t ^ δ * (√U * (2 ^ j * T₀) / (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d) ≤
      2 * B ^ (b * δ) * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) := by
  have hB0 : 0 < B := by linarith
  have hU0 : 0 < U := by linarith
  have hR0 : 0 < R := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hT0 : 0 < T₀ := lt_of_lt_of_le (by positivity) hT
  have ht0 : 0 < t := lt_trans (Real.rpow_pos_of_pos (mul_pos hB0 hU0) _) ht
  -- the factor `U^{3/2}` is at most `2^{δj}`
  have h32 : U ^ (3 / 2 : ℝ) ≤ 2 ^ (δ * j) := by
    have h1 : (B * U) ^ (P - b) ≤ 2 ^ j := by
      have h3 : (B * U) ^ P < 2 ^ j * (B * U) ^ b := by
        refine ht.trans_le (ht'.trans (mul_le_mul_of_nonneg_left ?_ h2.le))
        rw [Real.mul_rpow hB0.le hU0.le]
        exact hTb
      have h4 : (B * U) ^ (P - b) * (B * U) ^ b = (B * U) ^ P := by
        rw [← Real.rpow_add (mul_pos hB0 hU0)]
        congr 1
        ring
      rw [← h4] at h3
      exact (lt_of_mul_lt_mul_right h3 (Real.rpow_nonneg (by positivity) _)).le
    have h5 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hδ
    rw [two_rpow_mul_natCast, ← Real.rpow_mul (by positivity)] at h5
    refine le_trans ?_ h5
    refine (Real.rpow_le_rpow_of_exponent_le hU hP).trans ?_
    exact Real.rpow_le_rpow hU0.le (le_mul_of_one_le_left hU0.le hB)
      (le_trans (by norm_num) hP)
  have htδ : t ^ δ ≤ 2 ^ (δ * j) * (B ^ (b * δ) * U ^ (b * δ)) :=
    (Real.rpow_le_rpow ht0.le ht' hδ).trans (time_rpow_le hB hU hδ hT0.le hTb)
  have hfrac : √U * (2 ^ j * T₀) / (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d ≤
      U ^ (3 / 2 : ℝ) *
        (2 ^ j * T₀ * R ^ d / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * (U * R ^ 2))) := by
    have hl : 0 < (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d := by positivity
    have h1 : √U * (U * R ^ 2) ≤ U ^ (3 / 2 : ℝ) * R ^ d := by
      have e1 : √U * U = U ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        nth_rewrite 2 [← Real.rpow_one U]
        rw [← Real.rpow_add hU0]
        norm_num
      rw [← mul_assoc, e1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_trans (by norm_num) hd))
        (by positivity)
    have hX : 0 ≤ 2 ^ j * T₀ / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * (U * R ^ 2)) := by
      positivity
    refine le_of_eq_of_le ?_ (le_of_le_of_eq (mul_le_mul_of_nonneg_left h1 hX) ?_)
    · field_simp
    · field_simp
  refine (mul_le_mul htδ (hfrac.trans (mul_le_mul h32 (ratio_le hU hR0 hT')
    (by positivity) (by positivity))) (by positivity) (by positivity)).trans ?_
  have e3 : U ^ (b * δ) * U ^ (κ - 7 * κ * d / 16) ≤ U ^ (-(κ / 16)) := by
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    have := mul_le_mul_of_nonneg_left hd3 hκ
    linarith
  have e4 : (2 : ℝ) ^ (δ * j) * 2 ^ (δ * j) * 2 ^ ((1 - e * d) * j) ≤ 2 ^ (-(s' * j)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← neg_mul]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)
    linear_combination this
  calc 2 ^ (δ * j) * (B ^ (b * δ) * U ^ (b * δ)) *
        (2 ^ (δ * j) * (2 * U ^ (κ - 7 * κ * d / 16) * 2 ^ ((1 - e * d) * j)))
      = 2 * B ^ (b * δ) * (U ^ (b * δ) * U ^ (κ - 7 * κ * d / 16)) *
          (2 ^ (δ * j) * 2 ^ (δ * j) * 2 ^ ((1 - e * d) * j)) := by ring
    _ ≤ 2 * B ^ (b * δ) * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e3 (by positivity)) e4 (by positivity)
          (by positivity)

/-- A constant `a ≥ 0` is at most `B^a` if `B ≥ 2`. -/
theorem const_mul_rpow_le {a B x : ℝ} (ha : 0 ≤ a) (hB : 2 ≤ B) :
    a * B ^ x ≤ B ^ (x + a) := by
  have hB0 : 0 < B := by linarith
  rw [Real.rpow_add hB0, mul_comm]
  exact mul_le_mul_of_nonneg_left (W9.le_rpow_self_of_two_le hB ha) (Real.rpow_nonneg hB0.le _)

/-- (OSC) with its constant. -/
theorem osc_real {cO C M : ℝ} (hB : 2 ≤ B) (hU : 1 ≤ U) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) (hT : U * R ^ 2 * U ^ κ ≤ T₀) (hTb : T₀ ≤ B ^ b * U ^ b)
    (hbδ : b * δ ≤ κ / 16) (ha : δ + 2 * e - 1 - s ≤ -s') (hC : cO + b * δ + 2 ≤ C) :
    M * (B ^ cO * ((2 : ℝ) ^ j * T₀) ^ δ *
        (U * (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 * 2 ^ (-(s * j)) / (2 ^ j * T₀))) ≤
      M * (B ^ C * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) / 2) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  refine mul_le_mul_of_nonneg_left ?_ hM
  have hX := osc_power (j := j) hB1 hU hR hδ hT hTb hbδ ha
  refine le_of_eq_of_le (mul_assoc _ _ _) ?_
  refine (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hB0.le _)).trans ?_
  have h6 : 2 * B ^ (cO + b * δ) ≤ B ^ C :=
    (const_mul_rpow_le zero_le_two hB).trans (Real.rpow_le_rpow_of_exponent_le hB1 hC)
  have h8 : 0 ≤ U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg zero_le_two _)
  have h9 := mul_le_mul_of_nonneg_right h6 h8
  rw [Real.rpow_add hB0] at h9
  linear_combination h9 / 2

/-- (VAR) for `t ≤ (2KU)^P` with its constants. -/
theorem var_real_short {d : ℕ} (hd : 3 ≤ d) (hB : 2 ≤ B) (hU : 1 ≤ U) (hR : 0 < R)
    (hκ : 0 ≤ κ) (hT0 : 0 < T₀) (hT' : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) {P δ' detA Kv S2 cT C : ℝ}
    (hPδ : P * δ' ≤ κ / 16) (ha : 1 - e * d ≤ -s') (hdet : 0 < detA) (hKv : 0 ≤ Kv)
    (hS0 : 0 ≤ S2) (hS : S2 ≤ Kv / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * detA))
    (hC : cT + P * δ' + 16 * Kv ≤ C) (ht0 : 0 ≤ t) (htt' : t ≤ 2 ^ j * T₀) :
    (2 ^ j * T₀)⁻¹ *
        (B ^ cT * ((B * U) ^ P) ^ δ' * (t * S2 * (R ^ d * detA * (t / (U * R ^ 2))))) ≤
      B ^ C * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) / 8 := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hU0 : 0 < U := by linarith
  have ht'0 : (0 : ℝ) < 2 ^ j * T₀ := mul_pos (pow_pos two_pos j) hT0
  set l := R * U ^ (7 * κ / 16) * 2 ^ (e * j) with hl
  have hl0 : 0 < l :=
    mul_pos (mul_pos hR (Real.rpow_pos_of_pos hU0 _)) (Real.rpow_pos_of_pos two_pos _)
  have hld : 0 < l ^ d := pow_pos hl0 d
  have hXv : (B * U) ^ (P * δ') * (2 ^ j * T₀ * R ^ d / (l ^ d * (U * R ^ 2))) ≤
      2 * B ^ (P * δ') * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
    var_power_short hd hB1 hU hR hκ hT' hPδ ha
  have hBU : ((B * U) ^ P) ^ δ' = (B * U) ^ (P * δ') :=
    (Real.rpow_mul (mul_pos hB0 hU0).le _ _).symm
  rw [hBU]
  have h1 : (2 ^ j * T₀)⁻¹ * (t * S2 * (R ^ d * detA * (t / (U * R ^ 2)))) ≤
      Kv * (2 ^ j * T₀ * R ^ d / (l ^ d * (U * R ^ 2))) := by
    have h2 : (2 ^ j * T₀)⁻¹ * (t * t) ≤ 2 ^ j * T₀ := by
      rw [inv_mul_le_iff₀ ht'0]
      exact mul_le_mul htt' htt' ht0 ht'0.le
    have hG : 0 ≤ R ^ d * detA / (U * R ^ 2) :=
      div_nonneg (mul_nonneg (pow_nonneg hR.le _) hdet.le)
        (mul_nonneg hU0.le (sq_nonneg _))
    have h3 : (2 ^ j * T₀)⁻¹ * (t * S2 * (R ^ d * detA * (t / (U * R ^ 2)))) =
        ((2 ^ j * T₀)⁻¹ * (t * t)) * S2 * (R ^ d * detA / (U * R ^ 2)) := by
      ring
    rw [h3]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h2 hS hS0 ht'0.le) hG).trans_eq ?_
    field_simp
  have h4 : (2 ^ j * T₀)⁻¹ *
      (B ^ cT * (B * U) ^ (P * δ') * (t * S2 * (R ^ d * detA * (t / (U * R ^ 2))))) ≤
      (B ^ cT * Kv) * ((B * U) ^ (P * δ') * (2 ^ j * T₀ * R ^ d / (l ^ d * (U * R ^ 2)))) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B ^ cT * (B * U) ^ (P * δ') from
      mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg (mul_pos hB0 hU0).le _))
    linear_combination h5
  refine h4.trans ((mul_le_mul_of_nonneg_left hXv
    (mul_nonneg (Real.rpow_nonneg hB0.le _) hKv)).trans ?_)
  have h6 : 16 * Kv * B ^ (cT + P * δ') ≤ B ^ C :=
    (const_mul_rpow_le (mul_nonneg (by norm_num) hKv) hB).trans
      (Real.rpow_le_rpow_of_exponent_le hB1 hC)
  have h8 : 0 ≤ U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
    mul_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg zero_le_two _)
  have h9 := mul_le_mul_of_nonneg_right h6 h8
  rw [Real.rpow_add hB0] at h9
  linear_combination h9 / 8

/-- (VAR) for `t > (2KU)^P` with its constants. -/
theorem var_real_long {d : ℕ} (hd : 3 ≤ d) (hB : 2 ≤ B) (hU : 1 ≤ U) (hR : 1 ≤ R)
    (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hT : U * R ^ 2 * U ^ κ ≤ T₀)
    (hT' : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) (hTb : T₀ ≤ B ^ b * U ^ b) {P detA Kv S2 cv κg C : ℝ}
    (hP : 3 / 2 ≤ (P - b) * δ) (ht : (B * U) ^ P < t) (ht' : t ≤ 2 ^ j * T₀)
    (hbδ : b * δ ≤ κ / 16) (ha : 2 * δ + 1 - e * d ≤ -s') (hdet : B ^ (-(κg * d)) ≤ detA)
    (hKv : 0 ≤ Kv) (hS0 : 0 ≤ S2)
    (hS : S2 ≤ Kv / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * detA))
    (hC : cv + κg * d + b * δ + 16 * Kv ≤ C) :
    (2 ^ j * T₀)⁻¹ * (B ^ cv * t ^ δ * (√U * t ^ 2 * S2)) ≤
      B ^ C * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) / 8 := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hU0 : 0 < U := by linarith
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T₀ := lt_of_lt_of_le
    (mul_pos (mul_pos hU0 (pow_pos hR0 2)) (Real.rpow_pos_of_pos hU0 _)) hT
  have ht'0 : (0 : ℝ) < 2 ^ j * T₀ := mul_pos (pow_pos two_pos j) hT0
  have ht0 : 0 < t := lt_trans (Real.rpow_pos_of_pos (mul_pos hB0 hU0) _) ht
  set l := R * U ^ (7 * κ / 16) * 2 ^ (e * j) with hl
  have hl0 : 0 < l :=
    mul_pos (mul_pos hR0 (Real.rpow_pos_of_pos hU0 _)) (Real.rpow_pos_of_pos two_pos _)
  have hld : 0 < l ^ d := pow_pos hl0 d
  have hdet0 : 0 < detA := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hdet
  have hXv : t ^ δ * (√U * (2 ^ j * T₀) / l ^ d) ≤
      2 * B ^ (b * δ) * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
    var_power_long hd hB1 hU hR hκ hδ hT hT' hTb hP ht ht' hbδ ha
  have h1 : S2 ≤ Kv * B ^ (κg * d) / l ^ d := by
    have h2 : detA⁻¹ ≤ B ^ (κg * d) := by
      refine (inv_anti₀ (Real.rpow_pos_of_pos hB0 _) hdet).trans_eq ?_
      rw [Real.rpow_neg hB0.le, inv_inv]
    have h3 : Kv / (l ^ d * detA) = Kv / l ^ d * detA⁻¹ := by
      field_simp
    refine hS.trans ?_
    rw [h3]
    exact (mul_le_mul_of_nonneg_left h2 (div_nonneg hKv hld.le)).trans_eq (by ring)
  have htδ : 0 ≤ t ^ δ := Real.rpow_nonneg ht0.le _
  have hBc : 0 ≤ B ^ cv := Real.rpow_nonneg hB0.le _
  have h4 : (2 ^ j * T₀)⁻¹ * (B ^ cv * t ^ δ * (√U * t ^ 2 * S2)) ≤
      (B ^ cv * (Kv * B ^ (κg * d))) * (t ^ δ * (√U * (2 ^ j * T₀) / l ^ d)) := by
    have h5 : (2 ^ j * T₀)⁻¹ * t ^ 2 ≤ 2 ^ j * T₀ := by
      rw [inv_mul_le_iff₀ ht'0, ← sq]
      exact pow_le_pow_left₀ ht0.le ht' 2
    have h6 : (2 ^ j * T₀)⁻¹ * (B ^ cv * t ^ δ * (√U * t ^ 2 * S2)) =
        (B ^ cv * t ^ δ * √U) * (((2 ^ j * T₀)⁻¹ * t ^ 2) * S2) := by
      ring
    rw [h6]
    have h7 := mul_le_mul h5 h1 hS0 ht'0.le
    have h8 : 0 ≤ B ^ cv * t ^ δ * √U := mul_nonneg (mul_nonneg hBc htδ) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left h7 h8).trans_eq ?_
    ring
  refine h4.trans ((mul_le_mul_of_nonneg_left hXv
    (mul_nonneg hBc (mul_nonneg hKv (Real.rpow_nonneg hB0.le _)))).trans ?_)
  have h6 : 16 * Kv * B ^ (cv + κg * d + b * δ) ≤ B ^ C :=
    (const_mul_rpow_le (mul_nonneg (by norm_num) hKv) hB).trans
      (Real.rpow_le_rpow_of_exponent_le hB1 hC)
  have h8 : 0 ≤ U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) :=
    mul_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg zero_le_two _)
  have h9 := mul_le_mul_of_nonneg_right h6 h8
  rw [Real.rpow_add hB0, Real.rpow_add hB0] at h9
  linear_combination h9 / 8

/-- The length `l = R U^{7κ/16} 2^{ej}` satisfies `R ≤ l` and `U l² ≤ 2^j T₀`. -/
theorem length_facts (hU : 1 ≤ U) (hR : 0 < R) (hκ : 0 ≤ κ) (he : 0 ≤ e) (he2 : 2 * e ≤ 1)
    (hT : U * R ^ 2 * U ^ κ ≤ T₀) :
    R ≤ R * U ^ (7 * κ / 16) * 2 ^ (e * j) ∧
      U * (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 ≤ 2 ^ j * T₀ := by
  have hU0 : 0 < U := by linarith
  have h1 : 1 ≤ U ^ (7 * κ / 16) := Real.one_le_rpow hU (by linarith)
  have h2 : (1 : ℝ) ≤ 2 ^ (e * j) :=
    Real.one_le_rpow one_le_two (mul_nonneg he (Nat.cast_nonneg _))
  refine ⟨(le_mul_of_one_le_right hR.le h1).trans
    (le_mul_of_one_le_right (mul_nonneg hR.le (Real.rpow_nonneg hU0.le _)) h2), ?_⟩
  have h3 : (U ^ (7 * κ / 16)) ^ 2 ≤ U ^ κ := by
    rw [← Real.rpow_mul_natCast hU0.le]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    push_cast
    linarith
  have h4 : ((2 : ℝ) ^ (e * j)) ^ 2 ≤ 2 ^ j := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_natCast 2 j]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg (α := ℝ) j)
    push_cast
    linear_combination this
  have h5 : (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 ≤ R ^ 2 * U ^ κ * 2 ^ j := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) h4 (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hU0.le _))
  refine (mul_le_mul_of_nonneg_left h5 hU0.le).trans ?_
  calc U * (R ^ 2 * U ^ κ * 2 ^ j) = 2 ^ j * (U * R ^ 2 * U ^ κ) := by ring
    _ ≤ 2 ^ j * T₀ := mul_le_mul_of_nonneg_left hT (pow_nonneg zero_le_two _)

end HDHC.EllDecay
