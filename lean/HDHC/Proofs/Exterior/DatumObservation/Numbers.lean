module

public import HDHC.Defs.Exterior.ThinSetting
public import HDHC.Defs.Walk.Environment

/-!
# The difference of the two observations: moments and numbers

Elementary inequalities and the exponents of the two final estimates.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.ExtG

/-- The moment of order `a` from the norm in `L^a`. -/
theorem lintegral_pow_le_of_lqNorm {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ≥0∞} {a : ℕ} (ha : a ≠ 0) {b : ℝ≥0∞} (h : lqNorm a Z Q ≤ b) :
    ∫⁻ x, Z x ^ a ∂Q ≤ b ^ a := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha
  have h1 := ENNReal.rpow_le_rpow h (Nat.cast_nonneg a)
  rw [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel ha', ENNReal.rpow_one,
    ENNReal.rpow_natCast] at h1
  simpa only [ENNReal.rpow_natCast] using h1

/-- The Cauchy–Schwarz inequality with bounds for the second moments. -/
theorem lintegral_mul_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f Q) (hg : AEMeasurable g Q) {a b : ℝ≥0∞}
    (hfa : ∫⁻ x, f x ^ 2 ∂Q ≤ a ^ 2) (hgb : ∫⁻ x, g x ^ 2 ∂Q ≤ b ^ 2) :
    ∫⁻ x, f x * g x ∂Q ≤ a * b := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q (p := 2) (q := 2)
    Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  have h1 : ∀ {c d : ℝ≥0∞}, c ≤ d ^ 2 → c ^ (1 / 2 : ℝ) ≤ d := by
    intro c d hc
    refine (ENNReal.rpow_le_rpow hc (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  exact h.trans (mul_le_mul' (h1 hfa) (h1 hgb))

/-- The part of a number above a cut-off is bounded by a high power of the number. -/
theorem sq_sub_clip_le {M F : ℝ} (hM : 0 < M) {Q : ℕ} (hQ : Q ≠ 0) :
    (F - Exterior.clip M F) ^ 2 ≤ M ^ 2 / M ^ (2 * Q) * (F ^ 2) ^ Q := by
  have h0 : 0 ≤ M ^ 2 / M ^ (2 * Q) * (F ^ 2) ^ Q := by positivity
  by_cases hF : |F| ≤ M
  · have h1 : Exterior.clip M F = F := by
      obtain ⟨h2, h3⟩ := abs_le.1 hF
      rw [Exterior.clip, min_eq_right h3, max_eq_right h2]
    rw [h1, sub_self, zero_pow two_ne_zero]
    exact h0
  have hF' : M < |F| := not_le.1 hF
  have h1 : (F - Exterior.clip M F) ^ 2 ≤ F ^ 2 := by
    rw [Exterior.clip]
    rcases lt_abs.1 hF' with h2 | h2
    · rw [min_eq_left h2.le, max_eq_right (by linarith)]
      nlinarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      nlinarith
  refine h1.trans ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ
  have h2 : M ^ 2 ≤ F ^ 2 := by
    rw [← sq_abs F]
    exact pow_le_pow_left₀ hM.le hF'.le 2
  have h3 : M ^ 2 / M ^ (2 * (j + 1)) * (F ^ 2) ^ (j + 1) = F ^ 2 * (F ^ 2 / M ^ 2) ^ j := by
    have := hM.ne'
    rw [pow_mul, div_pow, pow_succ (M ^ 2), pow_succ (F ^ 2)]
    field_simp
  rw [Nat.succ_eq_add_one, h3]
  exact le_mul_of_one_le_right (sq_nonneg _)
    (one_le_pow₀ ((one_le_div (pow_pos hM 2)).2 h2))

/-- The volume of the test is at least `κ^{-2}`. -/
theorem testVol_number {U κ t vol V : ℝ} (hU1 : 1 ≤ U) (hκ0 : 0 < κ)
    (htlow : U ^ (2 + Exterior.alp) ≤ t)
    (htvol : t ≤ κ * U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) * vol)
    (hvol : vol ≤ κ * U ^ (2 * Exterior.alp + 4 * Exterior.eta) * V) : V⁻¹ ≤ κ ^ 2 := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hexp : κ⁻¹ ^ 2 ≤ V := by
    set e1 : ℝ := -(1 / 2) - Exterior.alp + Exterior.the / 2 with he1
    set e2 : ℝ := 2 * Exterior.alp + 4 * Exterior.eta with he2
    have h1 : U ^ (2 + Exterior.alp) ≤ κ ^ 2 * U ^ (e1 + e2) * V := by
      refine htlow.trans (htvol.trans ?_)
      refine (mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq ?_
      rw [Real.rpow_add hU0 e1 e2, he1]
      ring
    have h3 : U ^ (e1 + e2) ≤ U ^ (2 + Exterior.alp) :=
      Real.rpow_le_rpow_of_exponent_le hU1
        (by norm_num [he1, he2, Exterior.alp, Exterior.the, Exterior.eta])
    have h4 : 1 ≤ κ ^ 2 * V := by
      have h5 := h1.trans' h3
      rw [mul_right_comm] at h5
      exact (one_le_div (Real.rpow_pos_of_pos hU0 _)).2 h5 |>.trans_eq
        (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hU0 _).ne')
    rw [inv_pow, inv_le_iff_one_le_mul₀' (pow_pos hκ0 2)]
    exact h4
  refine (inv_anti₀ (pow_pos (inv_pos.2 hκ0) 2) hexp).trans_eq ?_
  rw [inv_pow, inv_inv]

/-- The exponents in the estimate of the difference of the observations. -/
theorem diff_number {U b κ CS CF c2 cm cA l N0 C V : ℝ} (hb0 : 0 < b) (hb1 : 1 ≤ b) (hU1 : 1 ≤ U)
    (hcA0 : 0 ≤ cA) (hl0 : 0 ≤ l) (hV0 : 0 < V) (hκ : κ = b ^ CS) (hCF : 0 ≤ CF) (hc2 : 0 ≤ c2)
    (hV : V⁻¹ ≤ κ ^ 2) (hN : 64 * (1024 + 4 * cA * 4 ^ 30) * l ≤ b ^ N0)
    (hC : N0 + CS * 3 + (CF + c2) + cm ≤ C) :
    64 * (κ * U) * (1024 * U ^ 100 * (b ^ CF * U ^ (-200 : ℝ) / V * (l * b ^ cm)) +
        4 * cA * 4 ^ 30 * (U ^ 37)⁻¹ * (b ^ c2 * U ^ (1 : ℝ) / V * (l * b ^ cm))) ≤
      b ^ C * U ^ (-1 : ℝ) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hκ0 : 0 < κ := hκ ▸ Real.rpow_pos_of_pos hb0 _
  have hmono : ∀ {a a' : ℝ}, a ≤ a' → b ^ a ≤ b ^ a' := fun ha =>
    Real.rpow_le_rpow_of_exponent_le hb1 ha
  have hinv : 0 ≤ U⁻¹ := inv_nonneg.2 hU0.le
  have hpow : ∀ j : ℕ, 1 ≤ j → (U ^ j)⁻¹ ≤ U⁻¹ := fun j hj =>
    inv_anti₀ hU0 (le_self_pow₀ hU1 (by omega))
  set B1 : ℝ := b ^ (CF + c2) with hB1
  have hB10 : 0 ≤ B1 := Real.rpow_nonneg hb0.le _
  have hcm' : 0 ≤ b ^ cm := Real.rpow_nonneg hb0.le _
  have e1 : U * (1024 * U ^ 100 * (b ^ CF * U ^ (-200 : ℝ) / V)) ≤ 1024 * B1 * κ ^ 2 * U⁻¹ := by
    have h4 : U * (1024 * U ^ 100 * (b ^ CF * U ^ (-200 : ℝ) / V)) =
        1024 * b ^ CF * V⁻¹ * (U ^ 99)⁻¹ := by
      have h5 : U ^ (-200 : ℝ) = (U ^ 200)⁻¹ := by
        rw [Real.rpow_neg hU0.le, ← Real.rpow_natCast]
        norm_num
      have h6 := hU0.ne'
      rw [h5, show U ^ 200 = U ^ 100 * U ^ 99 * U by rw [← pow_add, ← pow_succ]]
      field_simp
    rw [h4]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hmono (by linarith)) (by norm_num))
      hV (inv_nonneg.2 hV0.le) (by positivity)) (hpow 99 (by norm_num))
      (inv_nonneg.2 (pow_nonneg hU0.le _)) (by positivity)
  have e2 : U * (4 * cA * 4 ^ 30 * (U ^ 37)⁻¹ * (b ^ c2 * U ^ (1 : ℝ) / V)) ≤
      4 * cA * 4 ^ 30 * B1 * κ ^ 2 * U⁻¹ := by
    have h4 : U * (4 * cA * 4 ^ 30 * (U ^ 37)⁻¹ * (b ^ c2 * U ^ (1 : ℝ) / V)) =
        4 * cA * 4 ^ 30 * b ^ c2 * V⁻¹ * (U ^ 35)⁻¹ := by
      have h6 := hU0.ne'
      rw [Real.rpow_one, show U ^ 37 = U ^ 35 * U * U by rw [← pow_succ, ← pow_succ]]
      field_simp
    rw [h4]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hmono (by linarith)) (by positivity))
      hV (inv_nonneg.2 hV0.le) (by positivity)) (hpow 35 (by norm_num))
      (inv_nonneg.2 (pow_nonneg hU0.le _)) (by positivity)
  calc 64 * (κ * U) * (1024 * U ^ 100 * (b ^ CF * U ^ (-200 : ℝ) / V * (l * b ^ cm)) +
        4 * cA * 4 ^ 30 * (U ^ 37)⁻¹ * (b ^ c2 * U ^ (1 : ℝ) / V * (l * b ^ cm)))
      = 64 * κ * l * b ^ cm * (U * (1024 * U ^ 100 * (b ^ CF * U ^ (-200 : ℝ) / V)) +
          U * (4 * cA * 4 ^ 30 * (U ^ 37)⁻¹ * (b ^ c2 * U ^ (1 : ℝ) / V))) := by ring
    _ ≤ 64 * κ * l * b ^ cm * (1024 * B1 * κ ^ 2 * U⁻¹ + 4 * cA * 4 ^ 30 * B1 * κ ^ 2 * U⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
    _ = 64 * (1024 + 4 * cA * 4 ^ 30) * l * (κ ^ 3 * B1 * b ^ cm) * U⁻¹ := by ring
    _ ≤ b ^ N0 * (κ ^ 3 * B1 * b ^ cm) * U⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity)) hinv
    _ = b ^ (N0 + CS * 3 + (CF + c2) + cm) * U⁻¹ := by
        rw [Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_add hb0, hB1, hκ,
          show (b ^ CS) ^ 3 = b ^ (CS * 3) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
            norm_num]
        ring
    _ ≤ b ^ C * U ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_right (hmono hC) hinv

/-- The exponents in the estimate of the part above the cut-off. -/
theorem clip_number {U b κ CS cS C V vol : ℝ} {Q : ℕ} (hb0 : 0 < b) (hb1 : 1 ≤ b) (hU1 : 1 ≤ U)
    (hκ : κ = b ^ CS) (hQ : (Q : ℝ) = 10 ^ 8) (hV0 : 0 < V) (hvol0 : 0 ≤ vol)
    (hvol : vol ≤ κ * U ^ (2 * Exterior.alp + 4 * Exterior.eta) * V)
    (hC : (Q : ℝ) * (2 * cS + CS) ≤ C) :
    (U ^ (3 * Exterior.alp)) ^ 2 / (U ^ (3 * Exterior.alp)) ^ (2 * Q) *
        (b ^ cS * U ^ Exterior.tau / V *
          (b ^ cS * U ^ Exterior.tau * (U ^ (12 * Exterior.tau) * vol))) ^ Q ≤
      b ^ C * U ^ (-1 : ℝ) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  set M : ℝ := U ^ (3 * Exterior.alp) with hMdef
  set bS : ℝ := b ^ cS * U ^ Exterior.tau / V with hbS
  set bE : ℝ := b ^ cS * U ^ Exterior.tau * (U ^ (12 * Exterior.tau) * vol) with hbE
  have hbS0 : 0 ≤ bS := div_nonneg
    (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _)) hV0.le
  have hbE0 : 0 ≤ bE := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _))
    (mul_nonneg (Real.rpow_nonneg hU0.le _) hvol0)
  set e : ℝ := 14 * Exterior.tau + (2 * Exterior.alp + 4 * Exterior.eta) - 6 * Exterior.alp
    with he
  have hprod : bS * bE / M ^ 2 ≤ b ^ (2 * cS + CS) * U ^ e := by
    have h3 : vol / V ≤ κ * U ^ (2 * Exterior.alp + 4 * Exterior.eta) :=
      (div_le_iff₀ hV0).2 hvol
    have h4 : bS * bE = b ^ (2 * cS) * U ^ (14 * Exterior.tau) * (vol / V) := by
      rw [hbS, hbE, show 2 * cS = cS + cS by ring,
        show 14 * Exterior.tau = Exterior.tau + Exterior.tau + 12 * Exterior.tau by ring,
        Real.rpow_add hb0, Real.rpow_add hU0, Real.rpow_add hU0]
      ring
    have h5 : M ^ 2 = U ^ (6 * Exterior.alp) := by
      rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
      ring_nf
    rw [h4, h5, div_le_iff₀ (Real.rpow_pos_of_pos hU0 _)]
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.rpow_nonneg hb0.le _)
      (Real.rpow_nonneg hU0.le _))).trans_eq ?_
    have h6 : U ^ e * U ^ (6 * Exterior.alp) =
        U ^ (14 * Exterior.tau) * U ^ (2 * Exterior.alp + 4 * Exterior.eta) := by
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, he]
      ring_nf
    rw [mul_assoc (b ^ (2 * cS + CS)), h6, Real.rpow_add hb0, hκ]
    ring
  have hsplit : M ^ 2 / M ^ (2 * Q) * (bS * bE) ^ Q = M ^ 2 * (bS * bE / M ^ 2) ^ Q := by
    rw [div_pow, pow_mul]
    ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (mul_nonneg hbS0 hbE0) (sq_nonneg _)) hprod Q) (sq_nonneg _)).trans ?_
  have h7 : M ^ 2 * (b ^ (2 * cS + CS) * U ^ e) ^ Q =
      b ^ ((Q : ℝ) * (2 * cS + CS)) * U ^ (6 * Exterior.alp + Q * e) := by
    rw [mul_pow, ← Real.rpow_natCast (b ^ _), ← Real.rpow_mul hb0.le,
      ← Real.rpow_natCast (U ^ e), ← Real.rpow_mul hU0.le, hMdef,
      ← Real.rpow_natCast (U ^ _), ← Real.rpow_mul hU0.le, Real.rpow_add hU0,
      mul_comm (Q : ℝ) (2 * cS + CS), mul_comm (Q : ℝ) e,
      show 6 * Exterior.alp = 3 * Exterior.alp * ((2 : ℕ) : ℝ) by push_cast; ring]
    ring
  rw [h7]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb1 hC) ?_ (Real.rpow_nonneg hU0.le _)
    (Real.rpow_nonneg hb0.le _)
  refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
  rw [hQ, he]
  norm_num [Exterior.tau, Exterior.alp, Exterior.eta]

end HDHC.ExtG
