module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponents of the choice of the weights

Helpers for `IterationChoice.Stmt`: the powers of `2^j`, `U` and `B` in the bounds `O` and `Ξ`.
-/

public section

namespace HDHC.W9

/-- `(2K)^c · 4 · 2^{aj} · B^x · U^y ≤ (2K)^{c+8} B⁻¹ 2^{-s' j}` if the exponents allow it. -/
theorem collect_powers {β c B U a x y s' : ℝ} {j : ℕ} (hβ : 2 ≤ β) (hB : 1 ≤ B) (hU : 1 ≤ U)
    (ha : a ≤ -s') (hx : x ≤ -1) (hy : y ≤ 0) :
    β ^ c * 4 * (2 : ℝ) ^ (a * j) * B ^ x * U ^ y ≤ β ^ (c + 8) * B⁻¹ * 2 ^ (-(s' * j)) := by
  have hβ0 : 0 < β := by linarith
  have h1 : (2 : ℝ) ^ (a * j) ≤ 2 ^ (-(s' * j)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  have h2 : B ^ x ≤ B⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hB hx
  have h3 : U ^ y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hU hy
  have h4 : β ^ c * 4 ≤ β ^ (c + 8) := by
    rw [Real.rpow_add hβ0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hβ0.le _)
    have h5 : (2 : ℝ) ^ (8 : ℝ) ≤ β ^ (8 : ℝ) := Real.rpow_le_rpow (by norm_num) hβ (by norm_num)
    have h6 : (4 : ℝ) ≤ 2 ^ (8 : ℝ) := by norm_num
    exact h6.trans h5
  have h7 : 0 ≤ B ^ x := Real.rpow_nonneg (by linarith) _
  have h8 : 0 ≤ U ^ y := Real.rpow_nonneg (by linarith) _
  have h9 : 0 ≤ β ^ c * 4 := mul_nonneg (Real.rpow_nonneg hβ0.le _) (by norm_num)
  calc β ^ c * 4 * (2 : ℝ) ^ (a * j) * B ^ x * U ^ y
      ≤ β ^ (c + 8) * 2 ^ (-(s' * j)) * B⁻¹ * 1 := by
        refine mul_le_mul (mul_le_mul (mul_le_mul h4 h1 (by positivity) ?_) h2 h7 ?_) h3 h8 ?_
        · exact Real.rpow_nonneg hβ0.le _
        · exact mul_nonneg (Real.rpow_nonneg hβ0.le _) (by positivity)
        · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ0.le _) (by positivity))
            (inv_nonneg.2 (by linarith))
    _ = _ := by ring

variable {β c B U θ ρ δ e s s' T₀ l : ℝ} {j : ℕ}

/-- The oscillation bound `O`. -/
theorem osc_exponent (hβ : 2 ≤ β) (hB : 1 ≤ B) (hU : 1 ≤ U)
    (hT : B ^ (20 : ℝ) * U ^ θ ≤ T₀) (hl0 : 0 ≤ l)
    (hl : l ≤ 2 * (B ^ (9 : ℝ) * U ^ ρ * 2 ^ (e * j)))
    (ha : δ - s - 1 + 2 * e ≤ -s') (hx : -2 + 20 * δ ≤ -1) (hy : 1 + 2 * ρ - θ + θ * δ ≤ 0) :
    β ^ c * (2 ^ j * T₀) ^ δ * (U * l ^ 2 * 2 ^ (-(s * j)) / (2 ^ j * T₀)) ≤
      β ^ (c + 8) * B⁻¹ * 2 ^ (-(s' * j)) := by
  have hB0 : 0 < B := by linarith
  have hU0 : 0 < U := by linarith
  have hP : 0 < B ^ (20 : ℝ) * U ^ θ := by positivity
  have hT0 : 0 < T₀ := lt_of_lt_of_le hP hT
  have h2j : (2 : ℝ) ^ j = 2 ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  have h1 : T₀ ^ (δ - 1) ≤ B ^ (20 * (δ - 1)) * U ^ (θ * (δ - 1)) := by
    refine (Real.rpow_le_rpow_of_nonpos hP hT (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0.le,
      ← Real.rpow_mul hU0.le]
  have h2 : l ^ 2 ≤ 4 * (B ^ (18 : ℝ) * U ^ (2 * ρ) * 2 ^ (2 * e * j)) := by
    refine (pow_le_pow_left₀ hl0 hl 2).trans_eq ?_
    have h3 : ∀ y z : ℝ, 0 < y → (y ^ z) ^ 2 = y ^ (2 * z) := fun y z hy => by
      rw [← Real.rpow_natCast (y ^ z), ← Real.rpow_mul hy.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, mul_pow, h3 _ _ hB0, h3 _ _ hU0, h3 _ _ two_pos]
    norm_num [mul_assoc]
  have h4 : (2 ^ j * T₀) ^ δ / (2 ^ j * T₀) = 2 ^ ((j : ℝ) * (δ - 1)) * T₀ ^ (δ - 1) := by
    have h5 : 0 < (2 : ℝ) ^ j * T₀ := by positivity
    conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (2 ^ j * T₀), ← Real.rpow_add h5,
      ← sub_eq_add_neg, Real.mul_rpow (by positivity) hT0.le, h2j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hβc : 0 ≤ β ^ c := Real.rpow_nonneg (by linarith) _
  calc β ^ c * (2 ^ j * T₀) ^ δ * (U * l ^ 2 * 2 ^ (-(s * j)) / (2 ^ j * T₀))
      = β ^ c * ((2 ^ j * T₀) ^ δ / (2 ^ j * T₀)) * (U * l ^ 2 * 2 ^ (-(s * j))) := by ring
    _ ≤ β ^ c * (2 ^ ((j : ℝ) * (δ - 1)) * (B ^ (20 * (δ - 1)) * U ^ (θ * (δ - 1)))) *
          (U * (4 * (B ^ (18 : ℝ) * U ^ (2 * ρ) * 2 ^ (2 * e * j))) * 2 ^ (-(s * j))) := by
        rw [h4]
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (by positivity)) hβc) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hU0.le) (by positivity)
    _ = β ^ c * 4 * (2 : ℝ) ^ ((δ - s - 1 + 2 * e) * j) * B ^ (-2 + 20 * δ) *
          U ^ (1 + 2 * ρ - θ + θ * δ) := by
        have e1 : (2 : ℝ) ^ ((δ - s - 1 + 2 * e) * j) =
            2 ^ ((j : ℝ) * (δ - 1)) * 2 ^ (2 * e * j) * 2 ^ (-(s * j)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1
          ring
        have e2 : B ^ (-2 + 20 * δ) = B ^ (20 * (δ - 1)) * B ^ (18 : ℝ) := by
          rw [← Real.rpow_add hB0]
          congr 1
          ring
        have e3 : U ^ (1 + 2 * ρ - θ + θ * δ) = U ^ (θ * (δ - 1)) * U * U ^ (2 * ρ) := by
          have h6 : U ^ (θ * (δ - 1)) * U * U ^ (2 * ρ) =
              U ^ (θ * (δ - 1)) * U ^ (1 : ℝ) * U ^ (2 * ρ) := by rw [Real.rpow_one]
          rw [h6, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
          congr 1
          ring
        rw [e1, e2, e3]
        ring
    _ ≤ _ := collect_powers hβ hB hU ha hx hy

/-- The variance bound `Ξ`. -/
theorem var_exponent {dd : ℕ} (hβ : 2 ≤ β) (hB : 1 ≤ B) (hU : 1 ≤ U) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hT : B ^ (20 : ℝ) * U ^ θ ≤ T₀) (hT' : T₀ ≤ 2 * (B ^ (20 : ℝ) * U ^ θ))
    (hl : B ^ (9 : ℝ) * U ^ ρ * 2 ^ (e * j) ≤ l)
    (ha : δ + 1 - e * dd ≤ -s') (hx : 20 + 20 * δ - 9 * dd ≤ -1)
    (hy : 1 / 2 + θ + θ * δ - ρ * dd ≤ 0) :
    β ^ c * (2 ^ j * T₀) ^ δ * (√U * (2 ^ j * T₀) / l ^ dd) ≤
      β ^ (c + 8) * B⁻¹ * 2 ^ (-(s' * j)) := by
  have hB0 : 0 < B := by linarith
  have hU0 : 0 < U := by linarith
  have hP : 0 < B ^ (20 : ℝ) * U ^ θ := by positivity
  have hT0 : 0 < T₀ := lt_of_lt_of_le hP hT
  have h2j : (2 : ℝ) ^ j = 2 ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  have hx0 : 0 < B ^ (9 : ℝ) * U ^ ρ * 2 ^ (e * j) := by positivity
  have hl0 : 0 < l := lt_of_lt_of_le hx0 hl
  have h1 : T₀ ^ (1 + δ) ≤ 4 * (B ^ (20 * (1 + δ)) * U ^ (θ * (1 + δ))) := by
    refine (Real.rpow_le_rpow hT0.le hT' (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num) hP.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hB0.le, ← Real.rpow_mul hU0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 + δ ≤ 2)).trans_eq ?_
    norm_num
  have h2 : (l ^ dd)⁻¹ ≤ B ^ (-(9 * (dd : ℝ))) * U ^ (-(ρ * dd)) * 2 ^ (-(e * dd * j)) := by
    refine (inv_anti₀ (pow_pos hx0 dd) (pow_le_pow_left₀ hx0.le hl dd)).trans_eq ?_
    rw [← Real.rpow_natCast _ dd, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0.le,
      ← Real.rpow_mul hU0.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_inv,
      ← Real.rpow_neg hB0.le, ← Real.rpow_neg hU0.le, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have h4 : (2 ^ j * T₀) ^ δ * (2 ^ j * T₀) = 2 ^ ((j : ℝ) * (1 + δ)) * T₀ ^ (1 + δ) := by
    have h5 : 0 < (2 : ℝ) ^ j * T₀ := by positivity
    conv_lhs => arg 2; rw [← Real.rpow_one (2 ^ j * T₀)]
    rw [← Real.rpow_add h5, add_comm δ, Real.mul_rpow (by positivity) hT0.le, h2j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hβc : 0 ≤ β ^ c := Real.rpow_nonneg (by linarith) _
  calc β ^ c * (2 ^ j * T₀) ^ δ * (√U * (2 ^ j * T₀) / l ^ dd)
      = β ^ c * ((2 ^ j * T₀) ^ δ * (2 ^ j * T₀)) * √U * (l ^ dd)⁻¹ := by ring
    _ ≤ β ^ c * (2 ^ ((j : ℝ) * (1 + δ)) * (4 * (B ^ (20 * (1 + δ)) * U ^ (θ * (1 + δ))))) *
          √U * (B ^ (-(9 * (dd : ℝ))) * U ^ (-(ρ * dd)) * 2 ^ (-(e * dd * j))) := by
        rw [h4]
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (by positivity)) hβc) (Real.sqrt_nonneg _)) h2
          (by positivity) (by positivity)
    _ = β ^ c * 4 * (2 : ℝ) ^ ((δ + 1 - e * dd) * j) * B ^ (20 + 20 * δ - 9 * dd) *
          U ^ (1 / 2 + θ + θ * δ - ρ * dd) := by
        have e1 : (2 : ℝ) ^ ((δ + 1 - e * dd) * j) =
            2 ^ ((j : ℝ) * (1 + δ)) * 2 ^ (-(e * dd * j)) := by
          rw [← Real.rpow_add two_pos]
          congr 1
          ring
        have e2 : B ^ (20 + 20 * δ - 9 * dd) =
            B ^ (20 * (1 + δ)) * B ^ (-(9 * (dd : ℝ))) := by
          rw [← Real.rpow_add hB0]
          congr 1
          ring
        have e3 : U ^ (1 / 2 + θ + θ * δ - ρ * dd) =
            U ^ (θ * (1 + δ)) * √U * U ^ (-(ρ * dd)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
          congr 1
          ring
        rw [e1, e2, e3]
        ring
    _ ≤ _ := collect_powers hβ hB hU ha hx hy

/-- (EXP): `O + 4 Ξ ≤ η 2^{-s' j}` with `η = β^C B⁻¹`. -/
theorem exp_step {β B U θ ρ δ e s s' T₀ l cO cX C : ℝ} {j dd : ℕ} (hβ : 2 ≤ β) (hB : 1 ≤ B)
    (hU : 1 ≤ U) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20)
    (hT : B ^ (20 : ℝ) * U ^ θ ≤ T₀) (hT' : T₀ ≤ 2 * (B ^ (20 : ℝ) * U ^ θ))
    (hlx : B ^ (9 : ℝ) * U ^ ρ * 2 ^ (e * j) ≤ l)
    (hl : l ≤ 2 * (B ^ (9 : ℝ) * U ^ ρ * 2 ^ (e * j)))
    (hΦ : δ - s - 1 + 2 * e ≤ -s') (hΦ' : δ + 1 - e * dd ≤ -s') (hdd : 3 ≤ dd)
    (hy : 1 + 2 * ρ - θ + θ * δ ≤ 0) (hy' : 1 / 2 + θ + θ * δ - ρ * dd ≤ 0)
    (hcO : 0 ≤ cO) (hcX : 0 ≤ cX) (hC : cO + cX + 16 = C) :
    β ^ cO * (2 ^ j * T₀) ^ δ * (U * l ^ 2 * 2 ^ (-(s * j)) / (2 ^ j * T₀)) +
        4 * (β ^ cX * (2 ^ j * T₀) ^ δ * (√U * (2 ^ j * T₀) / l ^ dd)) ≤
      β ^ C * B⁻¹ * 2 ^ (-(s' * j)) := by
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 ≤ l := le_trans (by positivity) hlx
  have hdd' : (3 : ℝ) ≤ dd := by exact_mod_cast hdd
  have hO := osc_exponent (c := cO) (θ := θ) (ρ := ρ) (δ := δ) (e := e) (s := s) (s' := s')
    (T₀ := T₀) (l := l) (j := j) hβ hB hU hT hl0 hl hΦ (by linarith) hy
  have hX := var_exponent (c := cX) (θ := θ) (ρ := ρ) (δ := δ) (e := e) (s' := s') (T₀ := T₀)
    (l := l) (j := j) (dd := dd) hβ hB hU hδ0 (by linarith) hT hT' hlx hΦ' (by linarith) hy'
  have hsum : β ^ (cO + 8) + 4 * β ^ (cX + 8) ≤ β ^ C := by
    have h1 : β ^ (cO + 8) ≤ β ^ (cO + cX + 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : β ^ (cX + 8) ≤ β ^ (cO + cX + 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : (5 : ℝ) ≤ β ^ (8 : ℝ) :=
      le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) hβ (by norm_num : (0 : ℝ) ≤ 8))
    have h4 : β ^ C = β ^ (cO + cX + 8) * β ^ (8 : ℝ) := by
      rw [← Real.rpow_add hβ0, ← hC]
      ring_nf
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hβ0.le (cO + cX + 8))
    linarith
  have h2 : 0 ≤ B⁻¹ * (2 : ℝ) ^ (-(s' * j)) := by
    have : 0 ≤ B⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  refine (add_le_add hO (mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 4))).trans ?_
  have h3 := mul_le_mul_of_nonneg_right hsum h2
  linear_combination h3

end HDHC.W9
