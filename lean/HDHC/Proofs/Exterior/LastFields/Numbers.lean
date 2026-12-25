module

public import HDHC.Defs.Exterior.Class

/-!
# The numbers of (9.4)

Helpers of the target `LastFields.Stmt`: the two errors of C18.2c at the time `t`, multiplied by
`l²`, and the collection of the constants.
-/

public section

namespace HDHC.X1

theorem le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ x := by
  rcases le_total 1 x with h | h
  · have h1 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h
    norm_num at h1
    linarith
  · exact h.trans (Real.one_le_rpow one_le_two hx)

theorem le_base_rpow {x B : ℝ} (hx : 0 ≤ x) (hB : 2 ≤ B) : x ≤ B ^ x :=
  (le_two_rpow hx).trans (Real.rpow_le_rpow zero_le_two hB hx)

/-- `S_U` is a fixed power of `2KU`, from `‖M_U‖ ≥ (2K)^{-κ}`. -/
theorem radius_le {K U E κ N : ℝ} (hK : 1 ≤ 2 * K) (hU : 1 ≤ U) (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (hN : (2 * K) ^ (-κ) ≤ N) :
    (2 * K) ^ E * U ^ (Exterior.bet + 1 / 4) * N ^ (-(1 / 4) : ℝ) ≤
      (2 * K * U) ^ (E + κ + 1) := by
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : N ^ (-(1 / 4) : ℝ) ≤ (2 * K) ^ κ := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2K0 _) hN (by norm_num)).trans ?_
    rw [← Real.rpow_mul h2K0.le]
    exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have h2 : U ^ (Exterior.bet + 1 / 4) ≤ U ^ (E + κ + 1) := by
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    have : Exterior.bet + 1 / 4 ≤ 1 := by norm_num [Exterior.bet, Exterior.eps]
    linarith
  have h3 : (2 * K) ^ E * (2 * K) ^ κ ≤ (2 * K) ^ (E + κ + 1) := by
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  rw [Real.mul_rpow h2K0.le hU0.le]
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg hU0.le _))).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul h3 h2 (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg h2K0.le _)

/-- The time `t < 2 U Q²` is polynomial. -/
theorem time_le {K U Q t q : ℝ} (hK : 2 ≤ 2 * K) (hU : 1 ≤ U) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ (2 * K * U) ^ q) (ht : t ≤ 2 * (U * Q ^ 2)) :
    t ≤ (2 * K * U) ^ (2 * q + 2) := by
  have hU0 : 0 ≤ U := by linarith
  have h1 : 2 * U ≤ 2 * K * U := mul_le_mul_of_nonneg_right hK hU0
  have h2KU : 2 ≤ 2 * K * U :=
    (le_mul_of_one_le_right zero_le_two hU).trans h1
  have h2KU0 : 0 < 2 * K * U := by linarith
  have h2 : 2 * U ≤ (2 * K * U) ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact h1.trans (le_mul_of_one_le_right h2KU0.le (by linarith))
  have h3 : Q ^ 2 ≤ (2 * K * U) ^ (2 * q) := by
    refine (pow_le_pow_left₀ hQ0 hQ 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2KU0.le]
    congr 1
    push_cast
    ring
  refine ht.trans ?_
  rw [← mul_assoc, add_comm _ (2 : ℝ), Real.rpow_add h2KU0]
  exact mul_le_mul h2 h3 (sq_nonneg _) (Real.rpow_nonneg h2KU0.le _)

/-- `max(S_U, l)² / l² ≤ (2K)^{2C} (S_U / S_W)²` for `l ≥ S_W`. -/
theorem max_sq_div_le {B SF SW l C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hSW : 0 < SW)
    (hl : SW ≤ l) (h : SW ≤ B ^ C * SF) :
    max SF l ^ 2 / l ^ 2 ≤ B ^ (2 * C) * (SF ^ 2 / SW ^ 2) := by
  have hB0 : 0 < B := by linarith
  have hl0 : 0 < l := hSW.trans_le hl
  have h3 : 1 ≤ B ^ (2 * C) * (SF ^ 2 / SW ^ 2) := by
    have h4 : SW ^ 2 ≤ B ^ (2 * C) * SF ^ 2 := by
      refine (pow_le_pow_left₀ hSW.le h 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (B ^ C), ← Real.rpow_mul hB0.le, mul_comm C]
      norm_num
    rw [← mul_div_assoc, one_le_div (pow_pos hSW 2)]
    exact h4
  rcases le_total SF l with h' | h'
  · rw [max_eq_right h', div_self (pow_ne_zero _ hl0.ne')]
    exact h3
  · rw [max_eq_left h']
    have h5 : SF ^ 2 / l ^ 2 ≤ SF ^ 2 / SW ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hSW 2) (pow_le_pow_left₀ hSW.le hl 2)
    exact h5.trans (le_mul_of_one_le_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.one_le_rpow hB (by linarith)))

/-- The first error, `√U t / V`, with `V = l^d det A_W`. -/
theorem sq_mul_error_le {d : ℕ} {B U SF SW l t Q D C2 κ : ℝ} (hd : 4 ≤ d) (hB : 1 ≤ B)
    (hU : 1 ≤ U) (hSF : 1 ≤ SF) (hSW : 0 < SW) (hl : 1 ≤ l) (hD : 0 < D)
    (ht1 : U * Q ^ 2 ≤ t) (ht2 : t ≤ 2 * (U * Q ^ 2))
    (hratio : Q ^ 2 / l ^ 2 ≤ B ^ (2 * C2) * (SF ^ 2 / SW ^ 2))
    (hvol : B ^ (-(κ * ((d - 1 : ℕ) : ℝ) / 2)) *
      U ^ ((1 - Exterior.eta) * (2 * Exterior.bet + 1 / 2)) ≤ SW ^ 2 * D) :
    l ^ 2 * (√U * t / (l ^ d * D)) ≤
      2 * B ^ (2 * C2 + κ * ((d - 1 : ℕ) : ℝ) / 2) * (SF ^ 2 * U ^ (2 * Exterior.eta)) := by
  have hB0 : 0 < B := by linarith
  have hU0 : 0 < U := by linarith
  have hl0 : 0 < l := by linarith
  have ht0 : 0 ≤ t := le_trans (mul_nonneg hU0.le (sq_nonneg _)) ht1
  set κ' := κ * ((d - 1 : ℕ) : ℝ) / 2 with hκ'
  set p := (1 - Exterior.eta) * (2 * Exterior.bet + 1 / 2) with hp
  have h1 : l ^ 2 * (√U * t / (l ^ d * D)) ≤ √U * t / (l ^ 2 * D) := by
    have h2 : l ^ 4 ≤ l ^ d := pow_le_pow_right₀ hl hd
    calc l ^ 2 * (√U * t / (l ^ d * D)) ≤ l ^ 2 * (√U * t / (l ^ 4 * D)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
            (mul_nonneg (Real.sqrt_nonneg _) ht0) (mul_pos (pow_pos hl0 _) hD)
            (mul_le_mul_of_nonneg_right h2 hD.le)) (sq_nonneg _)
      _ = _ := by field_simp
  have hsq : √U * U = U ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU0]
    norm_num
  have h3 : √U * t / (l ^ 2 * D) ≤ 2 * U ^ (3 / 2 : ℝ) * (Q ^ 2 / l ^ 2) / D := by
    have h4 : √U * t ≤ 2 * U ^ (3 / 2 : ℝ) * Q ^ 2 := by
      refine (mul_le_mul_of_nonneg_left ht2 (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← hsq]; ring
    refine (div_le_div_of_nonneg_right h4 (mul_nonneg (sq_nonneg _) hD.le)).trans_eq ?_
    field_simp
  have h5 : (SW ^ 2 * D)⁻¹ ≤ B ^ κ' * U ^ (-p) := by
    have h6 := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hB0 _) (Real.rpow_pos_of_pos hU0 _)) hvol
    rw [mul_inv (B ^ (-κ')), ← Real.rpow_neg hB0.le, ← Real.rpow_neg hU0.le, neg_neg] at h6
    exact h6
  have h7 : U ^ (3 / 2 : ℝ) * U ^ (-p) ≤ U ^ (2 * Exterior.eta) := by
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    rw [hp]
    norm_num [Exterior.eta, Exterior.bet, Exterior.eps]
  refine h1.trans (h3.trans ?_)
  calc 2 * U ^ (3 / 2 : ℝ) * (Q ^ 2 / l ^ 2) / D
      ≤ 2 * U ^ (3 / 2 : ℝ) * (B ^ (2 * C2) * (SF ^ 2 / SW ^ 2)) / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio
          (mul_nonneg zero_le_two (Real.rpow_nonneg hU0.le _))) hD.le
    _ = 2 * B ^ (2 * C2) * SF ^ 2 * U ^ (3 / 2 : ℝ) * (SW ^ 2 * D)⁻¹ := by
        field_simp
    _ ≤ 2 * B ^ (2 * C2) * SF ^ 2 * U ^ (3 / 2 : ℝ) * (B ^ κ' * U ^ (-p)) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (Real.rpow_nonneg hB0.le _)) (sq_nonneg _)) (Real.rpow_nonneg hU0.le _))
    _ = 2 * (B ^ (2 * C2) * B ^ κ') * SF ^ 2 * (U ^ (3 / 2 : ℝ) * U ^ (-p)) := by ring
    _ ≤ 2 * (B ^ (2 * C2) * B ^ κ') * SF ^ 2 * U ^ (2 * Exterior.eta) :=
        mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg
          (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hB0.le _))) (sq_nonneg _))
    _ = _ := by rw [← Real.rpow_add hB0]; ring

/-- The second error, `(T₀ / t)^a`, with `1 - a = η₉ / (2 M')`. -/
theorem sq_mul_rpow_le {U SF l t T M' a : ℝ} (hU : 1 ≤ U) (hSF : 1 ≤ SF) (hl0 : 0 < l)
    (hT : 0 ≤ T) (ha : a = 1 - Exterior.eta / (2 * M')) (hM : 1 ≤ M')
    (hlU : l ≤ U ^ M') (hTS : T ≤ U * SF ^ 2) (ht : U * max SF l ^ 2 ≤ t) :
    l ^ 2 * (T / t) ^ a ≤ SF ^ 2 * U ^ Exterior.eta := by
  have hU0 : 0 < U := by linarith
  have hSF0 : 0 < SF := by linarith
  have hη : 0 < Exterior.eta := by norm_num [Exterior.eta]
  have h1a : 1 - a = Exterior.eta / (2 * M') := by rw [ha]; ring
  have ha1 : a ≤ 1 := by
    have : 0 ≤ Exterior.eta / (2 * M') := div_nonneg hη.le (by linarith)
    linarith
  have ha0 : 0 ≤ a := by
    have : Exterior.eta / (2 * M') ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact le_trans (b := (2 : ℝ)) (by norm_num [Exterior.eta]) (by linarith)
    linarith
  have hUη : 1 ≤ U ^ Exterior.eta := Real.one_le_rpow hU hη.le
  have hm : 0 < max SF l := lt_of_lt_of_le hl0 (le_max_right _ _)
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hU0 (pow_pos hm 2)) ht
  have hratio : T / t ≤ SF ^ 2 / max SF l ^ 2 := by
    rw [div_le_div_iff₀ ht0 (pow_pos hm 2)]
    calc T * max SF l ^ 2 ≤ U * SF ^ 2 * max SF l ^ 2 :=
          mul_le_mul_of_nonneg_right hTS (sq_nonneg _)
      _ = SF ^ 2 * (U * max SF l ^ 2) := by ring
      _ ≤ SF ^ 2 * t := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  rcases le_total l SF with h | h
  · have h2 : T / t ≤ 1 := by
      refine hratio.trans ?_
      rw [max_eq_left h, div_self (pow_ne_zero _ hSF0.ne')]
    calc l ^ 2 * (T / t) ^ a ≤ SF ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hl0.le h 2)
            (Real.rpow_le_one (div_nonneg hT ht0.le) h2 ha0)
            (Real.rpow_nonneg (div_nonneg hT ht0.le) _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hUη (sq_nonneg _)
  · rw [max_eq_right h] at hratio
    have hx : 0 < SF / l := div_pos hSF0 hl0
    have h2 : (T / t) ^ a ≤ (SF / l) ^ (2 * a) := by
      rw [Real.rpow_mul hx.le, Real.rpow_two, div_pow]
      exact Real.rpow_le_rpow (div_nonneg hT ht0.le) hratio ha0
    have h3 : l ^ 2 * (SF / l) ^ (2 * a) = SF ^ (2 * a) * l ^ (2 * (1 - a)) := by
      rw [Real.div_rpow hSF0.le hl0.le, ← Real.rpow_two,
        show 2 * (1 - a) = 2 - 2 * a by ring, Real.rpow_sub hl0]
      ring
    have h4 : SF ^ (2 * a) ≤ SF ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hSF (by linarith)
    have h5 : l ^ (2 * (1 - a)) ≤ U ^ Exterior.eta := by
      refine (Real.rpow_le_rpow hl0.le hlU (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul hU0.le, h1a]
      congr 1
      field_simp
    calc l ^ 2 * (T / t) ^ a ≤ l ^ 2 * (SF / l) ^ (2 * a) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := h3
      _ ≤ _ := mul_le_mul h4 h5 (Real.rpow_nonneg hl0.le _) (sq_nonneg _)

/-- The constants of the left side of C18.3. -/
theorem fields_number {B U δ η Cm Cf c1 SF l w E : ℝ} (hB : 2 ≤ B) (hU : 1 ≤ U) (hδ : 0 < δ)
    (hη : 0 ≤ η) (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf) (hc1 : 0 ≤ c1) (hl : 0 < l) (hw : w ≤ SF ^ 2)
    (hE : l ^ 2 * E ≤ 2 * B ^ c1 * (SF ^ 2 * U ^ (2 * η)) + SF ^ 2 * U ^ η) :
    Cm * (B ^ Cf * U ^ (δ / 2) * E) + B ^ Cm * U ^ (δ / 2) * (w / l ^ 2) ≤
      B ^ (Cm + Cf + c1 + Cm + 4) * U ^ δ * (SF ^ 2 * U ^ (2 * η) / l ^ 2) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hU0 : 0 < U := by linarith
  set P := SF ^ 2 * U ^ (2 * η) with hP
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hU0.le _)
  have hmono : ∀ {x y : ℝ}, x ≤ y → B ^ x ≤ B ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hB1 h
  have hpos : ∀ x : ℝ, 0 ≤ B ^ x := fun x => Real.rpow_nonneg hB0.le _
  have hUδ : U ^ (δ / 2) ≤ U ^ δ := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hwP : w ≤ P :=
    hw.trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hU (by linarith)))
  have hlE : l ^ 2 * E ≤ B ^ (c1 + 2) * P := by
    have h1 : SF ^ 2 * U ^ η ≤ P :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (sq_nonneg _)
    have h2 : 2 * B ^ c1 + 1 ≤ B ^ (c1 + 2) := by
      have h3 : 1 ≤ B ^ c1 := Real.one_le_rpow hB1 hc1
      have h4 : (4 : ℝ) ≤ B ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (hpos c1)
      rw [Real.rpow_add hB0]
      linarith
    refine hE.trans ((add_le_add le_rfl h1).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 hP0)
    ring
  have hconst : Cm * B ^ Cf * B ^ (c1 + 2) + B ^ Cm ≤ B ^ (Cm + Cf + c1 + Cm + 4) := by
    have h1 : Cm * B ^ Cf * B ^ (c1 + 2) ≤ B ^ (Cm + Cf + c1 + 2) := by
      have e : B ^ (Cm + Cf + c1 + 2) = B ^ Cm * B ^ Cf * B ^ (c1 + 2) := by
        rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]
        congr 1
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_base_rpow hCm hB) (hpos _)) (hpos _)
    have h2 : B ^ Cm ≤ B ^ (Cm + Cf + c1 + 2) := hmono (by linarith)
    have h3 : B ^ (Cm + Cf + c1 + 2 + 1) ≤ B ^ (Cm + Cf + c1 + Cm + 4) := hmono (by linarith)
    rw [Real.rpow_add hB0 _ 1, Real.rpow_one] at h3
    nlinarith [hpos (Cm + Cf + c1 + 2)]
  have key : Cm * (B ^ Cf * U ^ (δ / 2) * (l ^ 2 * E)) + B ^ Cm * U ^ (δ / 2) * w ≤
      B ^ (Cm + Cf + c1 + Cm + 4) * U ^ δ * P := by
    have hBU : 0 ≤ B ^ Cf * U ^ (δ / 2) := mul_nonneg (hpos _) (Real.rpow_nonneg hU0.le _)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlE hBU) hCm
    have h2 := mul_le_mul_of_nonneg_left hwP
      (mul_nonneg (hpos Cm) (Real.rpow_nonneg hU0.le (δ / 2)))
    calc _ ≤ Cm * (B ^ Cf * U ^ (δ / 2) * (B ^ (c1 + 2) * P)) + B ^ Cm * U ^ (δ / 2) * P :=
          add_le_add h1 h2
      _ = (Cm * B ^ Cf * B ^ (c1 + 2) + B ^ Cm) * (U ^ (δ / 2) * P) := by ring
      _ ≤ B ^ (Cm + Cf + c1 + Cm + 4) * (U ^ δ * P) :=
          mul_le_mul hconst (mul_le_mul_of_nonneg_right hUδ hP0)
            (mul_nonneg (Real.rpow_nonneg hU0.le _) hP0) (hpos _)
      _ = _ := by ring
  have hl2 : 0 < l ^ 2 := pow_pos hl 2
  have e : Cm * (B ^ Cf * U ^ (δ / 2) * E) + B ^ Cm * U ^ (δ / 2) * (w / l ^ 2) =
      (Cm * (B ^ Cf * U ^ (δ / 2) * (l ^ 2 * E)) + B ^ Cm * U ^ (δ / 2) * w) / l ^ 2 := by
    field_simp
  rw [e]
  refine (div_le_div_of_nonneg_right key hl2.le).trans_eq ?_
  ring

/-- The three bounds (9.4) from the bound of the left side of C18.3. -/
theorem fields_final {B U δ η κ CF S l X D R : ℝ} (hB : 2 ≤ B) (hU : 1 ≤ U) (hη : 0 ≤ η)
    (hκ : 1 ≤ κ) (hX : X = B ^ CF * U ^ δ * (S ^ 2 * U ^ (2 * η) / l ^ 2))
    (hD : D = S * U ^ (2 * η)) (hR : R = U ^ η) :
    U * X ≤ B ^ (CF + 2 * κ) * U ^ δ * (U * D ^ 2 / l ^ 2) ∧
      R * X ≤ B ^ (CF + 2 * κ) * U ^ δ * (R * D ^ 2 / l ^ 2) ∧
      2 * κ * R * X ≤ B ^ (CF + 2 * κ) * U ^ δ * (D ^ 2 / l ^ 2) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hU0 : 0 < U := by linarith
  set P := S ^ 2 * U ^ (2 * η) / l ^ 2 with hP
  have hP0 : 0 ≤ P :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hU0.le _)) (sq_nonneg _)
  have hY : D ^ 2 / l ^ 2 = U ^ (2 * η) * P := by
    rw [hD, hP]; ring
  have hR0 : 0 ≤ R := hR ▸ Real.rpow_nonneg hU0.le _
  have hUη : 1 ≤ U ^ (2 * η) := Real.one_le_rpow hU (by linarith)
  have hPY : P ≤ D ^ 2 / l ^ 2 := hY ▸ le_mul_of_one_le_left hP0 hUη
  have hL : 0 ≤ B ^ (CF + 2 * κ) * U ^ δ :=
    mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hU0.le _)
  have hXY : X ≤ B ^ (CF + 2 * κ) * U ^ δ * (D ^ 2 / l ^ 2) := by
    rw [hX]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)) (Real.rpow_nonneg hU0.le _)) hPY hP0 hL
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hXY hU0.le).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left hXY hR0).trans_eq ?_
    ring
  · have h1 : 2 * κ ≤ B ^ (2 * κ) := le_base_rpow (by linarith) hB
    have h2 : R ≤ U ^ (2 * η) := hR ▸ Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    have h3 : 2 * κ * R ≤ B ^ (2 * κ) * U ^ (2 * η) :=
      mul_le_mul h1 h2 hR0 (Real.rpow_nonneg hB0.le _)
    have hX0 : 0 ≤ B ^ CF * U ^ δ * P :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hU0.le _)) hP0
    rw [hX, hY, Real.rpow_add hB0]
    refine (mul_le_mul_of_nonneg_right h3 hX0).trans_eq ?_
    ring

end HDHC.X1
