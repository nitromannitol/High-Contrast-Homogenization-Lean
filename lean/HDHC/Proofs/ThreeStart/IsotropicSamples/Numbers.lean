module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.Scalar

/-!
# Isotropic averages: the powers of `2K`, `U` and `r`

Target `IsotropicSamples.Stmt`. Real inequalities only.
-/

public section

namespace HDHC.IsotropicT1

open LinearVarianceT1 (le_two_mul_rpow_ceil)

/-- The variance of the massive voltage and the remainder, for `r > U²`. -/
theorem large_radius_numbers {K U r t C₀ δ k0 clv w1 cS Θ Θ2 cm a ev : ℝ} {L j : ℕ} (hK : 1 ≤ K)
    (hU : 1 ≤ U) (hr : 1 ≤ r) (hrU' : U ^ 2 < r) (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) (ha0 : 0 < a)
    (ha1 : a < 1 / 2)
    (ha2 : 1 - 2 * a ≤ δ / 8) (hcS0 : 0 ≤ cS) (hΘ20 : 0 ≤ Θ2) (hev : 0 ≤ ev)
    (hrt2 : r ^ 2 ≤ t) (htup : t ≤ 2 * ((2 * K) ^ k0) ^ (20 : ℝ) * U * r ^ 2)
    (hLr : (L : ℝ) ≤ (C₀ + 1) * r) (hj1 : (r / U ^ 2) ^ 2 ≤ 2 ^ j)
    (hcm1 : (⌈72 * (C₀ + 2) * Θ2⌉₊ : ℝ) + (20 * k0 + clv + (1 + 20 * k0) * (δ / 16)) + 1 ≤ cm)
    (hcm2 : (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + w1 + 1 ≤ cm) :
    2 * (U * ((2 * K) ^ clv * t ^ (δ / 16) * (U * (t * (1 + L / √t)) * (Θ2 * (r ^ 3)⁻¹)) *
        (3 * ev))) +
      2 * (Θ ^ 2 * (cS * U * ((2 * K) ^ w1 * U ^ (δ / 8) * 2 ^ (-(a * j)))) * ev) ≤
      (2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 * (U * (U ^ 2 / r)) * ev := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have hUr : 1 ≤ U * r := one_le_mul_of_one_le_of_one_le hU hr
  have hUr0 : (0 : ℝ) < U * r := zero_lt_one.trans_le hUr
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) hrt2
  have hUδ : U ^ (δ / 8) ≤ (U * r) ^ (δ / 8) :=
    Real.rpow_le_rpow hU0.le (le_mul_of_one_le_right hU0.le hr) (by positivity)
  have h24 : 24 * Θ ^ 2 * cS ≤ (2 * K) ^ (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) := le_two_mul_rpow_ceil _ hK
  have hBk20 : ((2 * K) ^ k0) ^ (20 : ℝ) = (2 * K) ^ (20 * k0) := by
    rw [← Real.rpow_mul h2K0.le, mul_comm k0]
  have hx01 : 1 ≤ (r / U ^ 2) ^ 2 := one_le_pow₀ ((one_le_div (by positivity)).2 hrU'.le)
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = (r / U ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hx0] at hx01 hj1
  have hsqt : r ≤ √t := Real.le_sqrt_of_sq_le hrt2
  have hsqt0 : (0 : ℝ) < √t := hr0.trans_le hsqt
  have hLt2 : 1 + (L : ℝ) / √t ≤ C₀ + 2 := by
    have : (L : ℝ) / √t ≤ C₀ + 1 := by
      rw [div_le_iff₀ hsqt0]
      exact hLr.trans (mul_le_mul_of_nonneg_left hsqt (by linarith))
    linarith
  have htδ : t ^ (δ / 16) ≤ (2 * K) ^ ((1 + 20 * k0) * (δ / 16)) * (U * r) ^ (δ / 8) := by
    have h1 : t ≤ (2 * K) ^ (1 + 20 * k0) * (U * r) ^ (2 : ℝ) := by
      refine htup.trans ?_
      rw [hBk20, Real.rpow_add h2K0, Real.rpow_one, Real.rpow_two]
      have h2 : U * r ^ 2 ≤ (U * r) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hU two_ne_zero) (sq_nonneg _)
      have h3 : 2 * (2 * K) ^ (20 * k0) ≤ 2 * K * (2 * K) ^ (20 * k0) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h2K0.le _)
      rw [mul_assoc]
      exact mul_le_mul h3 h2 (mul_nonneg hU0.le (sq_nonneg _))
        (mul_nonneg h2K0.le (Real.rpow_nonneg h2K0.le _))
    refine (Real.rpow_le_rpow ht0.le h1 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hUr0.le _),
      ← Real.rpow_mul h2K0.le, ← Real.rpow_mul hUr0.le]
    congr 2
    ring
  have hdec : (2 : ℝ) ^ (-(a * j)) ≤ U ^ 2 / r * (U * r) ^ (δ / 8) := by
    have h1 : (2 : ℝ) ^ (-(a * j)) ≤ (U ^ 2 / r) ^ (2 * a) := by
      have h2 : (2 : ℝ) ^ (-(a * j)) = ((2 : ℝ) ^ j) ^ (-a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1
        ring
      have h3 : (U ^ 2 / r) ^ (2 * a) = x0 ^ (-a) := by
        rw [hx0, ← Real.rpow_natCast (r / U ^ 2), ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * -a = -(2 * a) by push_cast; ring,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [h2, h3]
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx01) hj1 (neg_nonpos.2 ha0.le)
    refine h1.trans ?_
    have h4 : (0 : ℝ) < U ^ 2 / r := div_pos (by positivity) hr0
    have h5 : (U ^ 2 / r) ^ (2 * a) = U ^ 2 / r * (r / U ^ 2) ^ (1 - 2 * a) := by
      rw [show r / U ^ 2 = (U ^ 2 / r)⁻¹ by rw [inv_div], Real.inv_rpow h4.le,
        ← Real.rpow_neg h4.le]
      conv_rhs => arg 1; rw [← Real.rpow_one (U ^ 2 / r)]
      rw [← Real.rpow_add h4]
      congr 1
      ring
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ h4.le
    have h6 : r / U ^ 2 ≤ U * r :=
      (div_le_self hr0.le (one_le_pow₀ hU)).trans (le_mul_of_one_le_left hr0.le hU)
    refine (Real.rpow_le_rpow (by positivity) h6 (by linarith)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hUr ha2
  set P : ℝ := U * (U ^ 2 / r) with hP
  have hP0 : 0 ≤ P := mul_nonneg hU0.le (div_nonneg (sq_nonneg _) hr0.le)
  set Q : ℝ := (U * r) ^ (δ / 4) with hQ
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hUr0.le _
  have hQ2 : Q ≤ (U * r) ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le hUr (by linarith)
  have hQ8 : (U * r) ^ (δ / 8) ≤ Q := Real.rpow_le_rpow_of_exponent_le hUr (by linarith)
  have hQQ : (U * r) ^ (δ / 8) * (U * r) ^ (δ / 8) = Q := by
    rw [hQ, ← Real.rpow_add hUr0]
    congr 1
    ring
  set A1 : ℝ := (2 * K) ^
    ((⌈72 * (C₀ + 2) * Θ2⌉₊ : ℝ) + (20 * k0 + clv + (1 + 20 * k0) * (δ / 16))) with hA1
  set A2 : ℝ := (2 * K) ^ ((⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + w1) with hA2
  have hA : A1 + A2 ≤ (2 * K) ^ cm := by
    have h1 : A1 ≤ (2 * K) ^ (cm - 1) := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    have h2 : A2 ≤ (2 * K) ^ (cm - 1) := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 2 * K by linarith)
      (Real.rpow_nonneg h2K0.le (cm - 1))
    have h4 : (2 * K) ^ (cm - 1) * (2 * K) = (2 * K) ^ cm := by
      rw [Real.rpow_sub_one h2K0.ne', div_mul_cancel₀ _ h2K0.ne']
    linarith
  have hvar' : 2 * (U * ((2 * K) ^ clv * t ^ (δ / 16) *
        (U * (t * (1 + L / √t)) * (Θ2 * (r ^ 3)⁻¹)) * (3 * ev))) ≤ A1 / 6 * Q * P * ev := by
    have h1 : (1 + (L : ℝ) / √t) ≤ C₀ + 2 := hLt2
    have h2 : t ≤ 2 * ((2 * K) ^ k0) ^ (20 : ℝ) * U * r ^ 2 := htup
    have h3 : t * (1 + L / √t) ≤ 2 * ((2 * K) ^ k0) ^ (20 : ℝ) * U * r ^ 2 * (C₀ + 2) :=
      mul_le_mul h2 h1 (add_nonneg zero_le_one
        (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
        (le_trans ht0.le h2)
    have h4 : (2 * K) ^ clv * t ^ (δ / 16) *
        (U * (t * (1 + L / √t)) * (Θ2 * (r ^ 3)⁻¹)) * (3 * ev) ≤
        (2 * K) ^ clv * ((2 * K) ^ ((1 + 20 * k0) * (δ / 16)) * (U * r) ^ (δ / 8)) *
          (U * (2 * ((2 * K) ^ k0) ^ (20 : ℝ) * U * r ^ 2 * (C₀ + 2)) * (Θ2 * (r ^ 3)⁻¹)) *
          (3 * ev) := by
      have h5 : (0 : ℝ) ≤ (2 * K) ^ clv := Real.rpow_nonneg h2K0.le _
      have h6 : (0 : ℝ) ≤ Θ2 * (r ^ 3)⁻¹ := mul_nonneg hΘ20 (by positivity)
      have h7 : (0 : ℝ) ≤ t * (1 + L / √t) := mul_nonneg ht0.le
        (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
      have h8 : (0 : ℝ) ≤ (2 * K) ^ ((1 + 20 * k0) * (δ / 16)) * (U * r) ^ (δ / 8) :=
        mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hUr0.le _)
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) hev)
      exact mul_le_mul (mul_le_mul_of_nonneg_left htδ h5)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hU0.le) h6)
        (mul_nonneg (mul_nonneg hU0.le h7) h6) (mul_nonneg h5 h8)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hU0.le) zero_le_two).trans ?_
    have h9 : 2 * (U * ((2 * K) ^ clv * ((2 * K) ^ ((1 + 20 * k0) * (δ / 16)) *
          (U * r) ^ (δ / 8)) *
          (U * (2 * ((2 * K) ^ k0) ^ (20 : ℝ) * U * r ^ 2 * (C₀ + 2)) * (Θ2 * (r ^ 3)⁻¹)) *
          (3 * ev))) =
        (72 * (C₀ + 2) * Θ2) * ((2 * K) ^ (20 * k0) * (2 * K) ^ clv *
          (2 * K) ^ ((1 + 20 * k0) * (δ / 16))) / 6 * (U * r) ^ (δ / 8) * P * ev := by
      rw [hBk20, hP]
      field_simp
      ring
    rw [h9]
    have h10 : (72 * (C₀ + 2) * Θ2) * ((2 * K) ^ (20 * k0) * (2 * K) ^ clv *
          (2 * K) ^ ((1 + 20 * k0) * (δ / 16))) ≤ A1 := by
      rw [hA1, Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_add h2K0]
      exact mul_le_mul_of_nonneg_right (le_two_mul_rpow_ceil _ hK) (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
        (Real.rpow_nonneg h2K0.le _))
    have hA10 : 0 ≤ A1 := Real.rpow_nonneg h2K0.le _
    gcongr
  have hrem' : 2 * (Θ ^ 2 * (cS * U * ((2 * K) ^ w1 * U ^ (δ / 8) * 2 ^ (-(a * j)))) * ev) ≤
      A2 / 6 * Q * P * ev := by
    have h1 : U ^ (δ / 8) * 2 ^ (-(a * j)) ≤ U ^ 2 / r * Q := by
      refine (mul_le_mul hUδ hdec (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg hUr0.le _)).trans_eq ?_
      rw [← hQQ]
      ring
    have h2 : 2 * (Θ ^ 2 * (cS * U * ((2 * K) ^ w1 * U ^ (δ / 8) * 2 ^ (-(a * j))))) =
        (2 * Θ ^ 2 * cS * (2 * K) ^ w1 * U) * (U ^ (δ / 8) * 2 ^ (-(a * j))) := by ring
    have h3 : 0 ≤ 2 * Θ ^ 2 * cS * (2 * K) ^ w1 * U :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hcS0)
        (Real.rpow_nonneg h2K0.le _)) hU0.le
    rw [← mul_assoc, h2]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 h3).trans ?_) hev
    have h4 : 12 * Θ ^ 2 * cS * (2 * K) ^ w1 ≤ A2 := by
      rw [hA2, Real.rpow_add h2K0]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h24) (Real.rpow_nonneg h2K0.le _)
      have := mul_nonneg (sq_nonneg Θ) hcS0
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hP0 hQ0)
    have h6 : 2 * Θ ^ 2 * cS * (2 * K) ^ w1 * U * (U ^ 2 / r * Q) =
        (12 * Θ ^ 2 * cS * (2 * K) ^ w1) * (P * Q) / 6 := by rw [hP]; ring
    rw [h6]
    linarith
  refine (add_le_add hvar' hrem').trans ?_
  have h1 : A1 / 6 * Q * P * ev + A2 / 6 * Q * P * ev =
      (A1 + A2) * Q / 6 * P * ev := by ring
  rw [h1]
  have h2 : (0 : ℝ) ≤ (2 * K) ^ cm := Real.rpow_nonneg h2K0.le _
  gcongr

/-- Small radii. -/
theorem small_radius_numbers {K U r δ w1 cS Θ cm : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hr : 1 ≤ r)
    (hδ : 0 < δ) (hcm2 : (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + w1 + 1 ≤ cm) :
    4 * Θ ^ 2 * cS * U * ((2 * K) ^ w1 * U ^ (δ / 8)) ≤
      (2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 * U := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hUr : 1 ≤ U * r := one_le_mul_of_one_le_of_one_le hU hr
  have h24 : 24 * Θ ^ 2 * cS ≤ (2 * K) ^ (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) := le_two_mul_rpow_ceil _ hK
  have h6 : 24 * Θ ^ 2 * cS * (2 * K) ^ w1 ≤ (2 * K) ^ cm := by
    refine (mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg h2K0.le _)).trans ?_
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h7 : U ^ (δ / 8) ≤ (U * r) ^ (δ / 2) :=
    (Real.rpow_le_rpow hU0.le (le_mul_of_one_le_right hU0.le hr) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hUr (by linarith))
  have h8 := mul_le_mul h6 h7 (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg h2K0.le _)
  have h9 := mul_le_mul_of_nonneg_right h8 hU0.le
  linarith

/-- The bound of the higher moment is a power of `2KUr`. -/
theorem moment_numbers {K U r cS Θ α β X : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hr : 1 ≤ r)
    (hX : (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + 1 + max α 0 + max β 0 ≤ X) :
    24 * Θ ^ 2 * cS * U * ((2 * K * U) ^ α * (2 * K) ^ β) ≤ (2 * K * (U * r)) ^ X := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hUr : 1 ≤ U * r := one_le_mul_of_one_le_of_one_le hU hr
  have hUr0 : (0 : ℝ) < U * r := zero_lt_one.trans_le hUr
  have h2KU : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : (0 : ℝ) < 2 * K * U := zero_lt_one.trans_le h2KU
  have h2KUr : 1 ≤ 2 * K * (U * r) := one_le_mul_of_one_le_of_one_le h2K hUr
  have h2KUr0 : (0 : ℝ) < 2 * K * (U * r) := zero_lt_one.trans_le h2KUr
  have hle : 2 * K * U ≤ 2 * K * (U * r) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hU0.le hr) h2K0.le
  have h4 : (2 * K) ≤ 2 * K * (U * r) := le_mul_of_one_le_right h2K0.le hUr
  have h5 : 24 * Θ ^ 2 * cS ≤ (2 * K * (U * r)) ^ (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) :=
    (le_two_mul_rpow_ceil _ hK).trans (Real.rpow_le_rpow h2K0.le h4 (Nat.cast_nonneg _))
  have h6 : U ≤ (2 * K * (U * r)) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (le_mul_of_one_le_right hU0.le hr).trans (le_mul_of_one_le_left hUr0.le h2K)
  have h7 : (2 * K * U) ^ α ≤ (2 * K * (U * r)) ^ max α 0 :=
    (Real.rpow_le_rpow_of_exponent_le h2KU (le_max_left _ _)).trans
      (Real.rpow_le_rpow h2KU0.le hle (le_max_right _ _))
  have h8 : (2 * K) ^ β ≤ (2 * K * (U * r)) ^ max β 0 :=
    (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)).trans
      (Real.rpow_le_rpow h2K0.le h4 (le_max_right _ _))
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2KUr hX)
  rw [Real.rpow_add h2KUr0, Real.rpow_add h2KUr0, Real.rpow_add h2KUr0]
  have h10 : ∀ x : ℝ, 0 ≤ (2 * K * (U * r)) ^ x := fun x => Real.rpow_nonneg h2KUr0.le _
  refine le_trans (le_of_eq (mul_assoc _ _ _).symm) ?_
  exact mul_le_mul (mul_le_mul (mul_le_mul h5 h6 hU0.le (h10 _)) h7
    (Real.rpow_nonneg h2KU0.le _) (mul_nonneg (h10 _) (h10 _))) h8
    (Real.rpow_nonneg h2K0.le _) (mul_nonneg (mul_nonneg (h10 _) (h10 _)) (h10 _))

/-- The loss after the near weight has been removed. -/
theorem loss_numbers {K V δ cL cm c M : ℝ} (hK : 1 ≤ K) (hV : 1 ≤ V) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hc : cL + max cm 0 + 1 ≤ c) :
    (2 * K) ^ cL * V ^ (δ / 2) * ((2 * K) ^ cm * V ^ (δ / 2) * M + M) ≤
      (2 * K) ^ c * V ^ δ * M := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hV0 : (0 : ℝ) < V := zero_lt_one.trans_le hV
  have hVd : 1 ≤ V ^ (δ / 2) := Real.one_le_rpow hV (by positivity)
  have hm : 1 ≤ (2 * K) ^ max cm 0 := Real.one_le_rpow h2K (le_max_right _ _)
  have h1 : (2 * K) ^ cm * V ^ (δ / 2) + 1 ≤ (2 * K) ^ (max cm 0 + 1) * V ^ (δ / 2) := by
    have h2 : (2 * K) ^ cm ≤ (2 * K) ^ max cm 0 :=
      Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hVd)
    have h4 := one_le_mul_of_one_le_of_one_le hm hVd
    rw [Real.rpow_add h2K0, Real.rpow_one]
    have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 2 * K by linarith)
      (zero_le_one.trans h4)
    nlinarith
  have h6 : (2 * K) ^ cL * (2 * K) ^ (max cm 0 + 1) ≤ (2 * K) ^ c := by
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h7 : V ^ (δ / 2) * V ^ (δ / 2) = V ^ δ := by
    rw [← Real.rpow_add hV0, add_halves]
  have h8 : (2 * K) ^ cm * V ^ (δ / 2) * M + M = ((2 * K) ^ cm * V ^ (δ / 2) + 1) * M := by ring
  rw [h8, ← mul_assoc, ← h7]
  refine mul_le_mul_of_nonneg_right ?_ hM
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (zero_le_one.trans hVd))).trans ?_
  have h9 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (zero_le_one.trans hVd)
    (zero_le_one.trans hVd))
  refine le_trans (le_of_eq (by ring)) h9

end HDHC.IsotropicT1
