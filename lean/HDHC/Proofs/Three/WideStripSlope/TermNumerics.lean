module

public import HDHC.Proofs.Compact.ChainMoments
public import HDHC.Proofs.Three.WideStripSlope.Levels

/-!
# The constants of the terms of the first slope

Helper of `WideStripSlope.Stmt`. The bounds of the price and of the slopes of one term of the chain,
from the radius `S_Z` of its level, the matrix `M_Z` and the width `w` of the strip.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H8

/-- The sizes of one term: `U` the level, `Z` the level of the term, `S` its radius, `m = ‖M_Z‖`
and `w` the width. -/
structure TermSizes (β E Cw K U Z S m w : ℝ) : Prop where
  one_lt_K : 1 < K
  half_le : 1 / 2 ≤ β
  one_le_Z : 1 ≤ Z
  Z_le : Z ≤ U
  one_le_S : 1 ≤ S
  m_pos : 0 < m
  radius_sq : S ^ 2 * m = (2 * K) ^ (2 * E) * Z ^ (2 * β + 1)
  norm_le : m ≤ (2 * K) ^ (4 * E) * Z
  width_sq : w ^ 2 = (2 * K) ^ (2 * Cw) * U ^ (2 * β + 1)
  width_pos : 0 < w
  E_le : 2 * |E| ≤ Cw

namespace TermSizes

variable {β E Cw K U Z S m w : ℝ}

theorem one_le_U (h : TermSizes β E Cw K U Z S m w) : 1 ≤ U := h.one_le_Z.trans h.Z_le

theorem Cw_nonneg (h : TermSizes β E Cw K U Z S m w) : 0 ≤ Cw :=
  le_trans (mul_nonneg zero_le_two (abs_nonneg E)) h.E_le

theorem sq_le_width (h : TermSizes β E Cw K U Z S m w) : U ^ 2 ≤ w ^ 2 := by
  have h1 : 1 ≤ 2 * K := by linarith [h.one_lt_K]
  rw [h.width_sq]
  have h2 : U ^ 2 ≤ U ^ (2 * β + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h.one_le_U (by
      have := h.half_le
      push_cast
      linarith)
  refine h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith [h.one_le_U]) _) ?_)
  exact Real.one_le_rpow h1 (by linarith [h.Cw_nonneg])

theorem U_le_width (h : TermSizes β E Cw K U Z S m w) : U ≤ w ^ 2 := by
  refine le_trans ?_ h.sq_le_width
  have := h.one_le_U
  nlinarith

theorem norm_le_width (h : TermSizes β E Cw K U Z S m w) : m ≤ w ^ 2 := by
  have h1 : 1 ≤ 2 * K := by linarith [h.one_lt_K]
  have hU := h.one_le_U
  refine h.norm_le.trans ?_
  rw [h.width_sq]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 ?_) ?_ (by linarith [h.one_le_Z])
    (Real.rpow_nonneg (by linarith) _)
  · have := h.E_le
    have := le_abs_self E
    linarith
  · refine h.Z_le.trans ?_
    conv_lhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith [h.half_le])

theorem one_le_R (h : TermSizes β E Cw K U Z S m w) : 1 ≤ w / √m := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 h.m_pos), one_mul, ← Real.sqrt_sq h.width_pos.le]
  exact Real.sqrt_le_sqrt h.norm_le_width

theorem R_sq (h : TermSizes β E Cw K U Z S m w) : (w / √m) ^ 2 = w ^ 2 / m := by
  rw [div_pow, Real.sq_sqrt h.m_pos.le]

/-- `S² m / w²` is a negative power of `U / Z`. -/
theorem ratio_eq (h : TermSizes β E Cw K U Z S m w) :
    S ^ 2 * m / w ^ 2 = (2 * K) ^ (2 * E - 2 * Cw) * (Z / U) ^ (2 * β + 1) := by
  have h2K : 0 < 2 * K := by linarith [h.one_lt_K]
  have hZ0 : 0 ≤ Z := by linarith [h.one_le_Z]
  have hU0 : 0 ≤ U := by linarith [h.one_le_U]
  rw [h.radius_sq, h.width_sq, Real.rpow_sub h2K, Real.div_rpow hZ0 hU0, div_mul_div_comm]

theorem exponent_le (h : TermSizes β E Cw K U Z S m w) :
    (2 * K) ^ (2 * E - 2 * Cw) ≤ (2 * K) ^ (2 * |E|) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [h.one_lt_K]) (by
    have := le_abs_self E
    have := h.Cw_nonneg
    linarith)

theorem ratio_le (h : TermSizes β E Cw K U Z S m w) : S ^ 2 * m / w ^ 2 ≤ (2 * K) ^ (2 * |E|) := by
  have h2K : 0 < 2 * K := by linarith [h.one_lt_K]
  have hZ0 : 0 ≤ Z := by linarith [h.one_le_Z]
  have hU0 : 0 < U := by linarith [h.one_le_U]
  rw [h.ratio_eq]
  have h1 : (Z / U) ^ (2 * β + 1) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hZ0 hU0.le) ((div_le_one hU0).2 h.Z_le)
      (by linarith [h.half_le])
  calc _ ≤ (2 * K) ^ (2 * |E|) * 1 := mul_le_mul h.exponent_le h1
        (Real.rpow_nonneg (div_nonneg hZ0 hU0.le) _) (Real.rpow_nonneg h2K.le _)
    _ = _ := mul_one _

theorem ratio_level_le (h : TermSizes β E Cw K U Z S m w) :
    U / Z * (S ^ 2 * m / w ^ 2) ≤ (2 * K) ^ (2 * |E|) := by
  have h2K : 0 < 2 * K := by linarith [h.one_lt_K]
  have hZ0 : 0 < Z := by linarith [h.one_le_Z]
  have hU0 : 0 < U := by linarith [h.one_le_U]
  rw [h.ratio_eq]
  have e : U / Z * (Z / U) ^ (2 * β + 1) = (Z / U) ^ (2 * β) := by
    have h1 : 0 < Z / U := div_pos hZ0 hU0
    rw [Real.rpow_add h1, Real.rpow_one]
    field_simp
  have h1 : (Z / U) ^ (2 * β) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hZ0.le hU0.le) ((div_le_one hU0).2 h.Z_le)
      (by linarith [h.half_le])
  rw [mul_left_comm, e]
  calc _ ≤ (2 * K) ^ (2 * |E|) * 1 := mul_le_mul h.exponent_le h1
        (Real.rpow_nonneg (div_nonneg hZ0.le hU0.le) _) (Real.rpow_nonneg h2K.le _)
    _ = _ := mul_one _

/-- The price of one term at the second moment. -/
theorem form_bound (h : TermSizes β E Cw K U Z S m w) {CP Θ X CX e : ℝ} (hΘ : 1 ≤ Θ)
    (hX0 : 0 ≤ X) (hX : X ≤ (2 * K) ^ CX * U ^ e) :
    (2 * K) ^ CP * (Θ ^ 2 * (U / Z) * (X * S ^ 2) / (w / √m) ^ 2) ≤
      (2 * K) ^ (CP + 2 * Θ + CX + 2 * |E|) * U ^ e := by
  have h2K : 0 < 2 * K := by linarith [h.one_lt_K]
  have hZ0 : 0 < Z := by linarith [h.one_le_Z]
  have hU0 : 0 < U := by linarith [h.one_le_U]
  have hm := h.m_pos
  have hw := h.width_pos
  have hΘK : Θ ^ 2 ≤ (2 * K) ^ (2 * Θ) := by
    have h1 : Θ ≤ (2 * K) ^ Θ := HDHC.le_two_mul_rpow h.one_lt_K hΘ
    rw [mul_comm 2 Θ, Real.rpow_mul h2K.le, Real.rpow_two]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have e1 : Θ ^ 2 * (U / Z) * (X * S ^ 2) / (w / √m) ^ 2 =
      Θ ^ 2 * X * (U / Z * (S ^ 2 * m / w ^ 2)) := by
    rw [h.R_sq]
    field_simp
  have h0 : 0 ≤ U / Z * (S ^ 2 * m / w ^ 2) :=
    mul_nonneg (div_nonneg hU0.le hZ0.le)
      (div_nonneg (mul_nonneg (sq_nonneg _) hm.le) (sq_nonneg _))
  rw [e1]
  have h3 : Θ ^ 2 * X * (U / Z * (S ^ 2 * m / w ^ 2)) ≤
      (2 * K) ^ (2 * Θ) * ((2 * K) ^ CX * U ^ e) * (2 * K) ^ (2 * |E|) :=
    mul_le_mul (mul_le_mul hΘK hX hX0 (Real.rpow_nonneg h2K.le _)) h.ratio_level_le h0
      (mul_nonneg (Real.rpow_nonneg h2K.le _)
        (mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hU0.le _)))
  refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2K.le CP)).trans_eq ?_
  rw [Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_add h2K]
  ring

/-- The slopes of one term at the second moment. -/
theorem slope_bound (h : TermSizes β E Cw K U Z S m w) {CP Θ X CX e : ℝ} (hΘ : 1 ≤ Θ)
    (hX0 : 0 ≤ X) (hX : X ≤ (2 * K) ^ CX * U ^ e) :
    (2 * K) ^ CP * (Θ ^ 2 * U * (X * S ^ 2) / (w / √m) ^ 2 * (1 / S + 1 / w) ^ 2) ≤
      (2 * K) ^ (CP + 2 * Θ + CX + 4 * |E| + 2) * U ^ e := by
  have h2K : 0 < 2 * K := by linarith [h.one_lt_K]
  have h2K1 : 1 ≤ 2 * K := by linarith [h.one_lt_K]
  have h2K2 : 2 ≤ 2 * K := by linarith [h.one_lt_K]
  have hZ0 : 0 < Z := by linarith [h.one_le_Z]
  have hU0 : 0 < U := by linarith [h.one_le_U]
  have hm := h.m_pos
  have hw := h.width_pos
  have hS0 : 0 < S := by linarith [h.one_le_S]
  have hΘK : Θ ^ 2 ≤ (2 * K) ^ (2 * Θ) := by
    have h1 : Θ ≤ (2 * K) ^ Θ := HDHC.le_two_mul_rpow h.one_lt_K hΘ
    rw [mul_comm 2 Θ, Real.rpow_mul h2K.le, Real.rpow_two]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hA : U * m / w ^ 2 ≤ (2 * K) ^ (4 * |E|) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : m ≤ (2 * K) ^ (4 * |E|) * U :=
      h.norm_le.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1
        (by linarith [le_abs_self E])) h.Z_le hZ0.le (Real.rpow_nonneg h2K.le _))
    calc U * m ≤ U * ((2 * K) ^ (4 * |E|) * U) := mul_le_mul_of_nonneg_left h1 hU0.le
      _ = (2 * K) ^ (4 * |E|) * U ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.sq_le_width (Real.rpow_nonneg h2K.le _)
  have hB : U * (S ^ 2 * m / w ^ 2) / w ^ 2 ≤ (2 * K) ^ (4 * |E|) := by
    rw [mul_div_right_comm]
    have h1 : U / w ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h.U_le_width
    have h2 : S ^ 2 * m / w ^ 2 ≤ (2 * K) ^ (4 * |E|) :=
      h.ratio_le.trans (Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith [abs_nonneg E]))
    calc _ ≤ 1 * (2 * K) ^ (4 * |E|) := mul_le_mul h1 h2
          (div_nonneg (mul_nonneg (sq_nonneg _) hm.le) (sq_nonneg _)) zero_le_one
      _ = _ := one_mul _
  have hinv : (1 / S + 1 / w) ^ 2 ≤ 2 * (1 / S ^ 2 + 1 / w ^ 2) := by
    have h1 := sq_nonneg (1 / S - 1 / w)
    have e1 : 1 / S ^ 2 = (1 / S) ^ 2 := by rw [div_pow, one_pow]
    have e2 : 1 / w ^ 2 = (1 / w) ^ 2 := by rw [div_pow, one_pow]
    rw [e1, e2]
    nlinarith
  have e1 : Θ ^ 2 * U * (X * S ^ 2) / (w / √m) ^ 2 * (2 * (1 / S ^ 2 + 1 / w ^ 2)) =
      Θ ^ 2 * X * (2 * (U * m / w ^ 2 + U * (S ^ 2 * m / w ^ 2) / w ^ 2)) := by
    rw [h.R_sq]
    field_simp
  have h3 : Θ ^ 2 * U * (X * S ^ 2) / (w / √m) ^ 2 * (1 / S + 1 / w) ^ 2 ≤
      (2 * K) ^ (2 * Θ) * ((2 * K) ^ CX * U ^ e) * ((2 * K) ^ (4 * |E|) * (2 * K) ^ (2 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hinv (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      hU0.le) (mul_nonneg hX0 (sq_nonneg _))) (sq_nonneg _))).trans ?_
    rw [e1]
    have h4 : 2 * (U * m / w ^ 2 + U * (S ^ 2 * m / w ^ 2) / w ^ 2) ≤
        (2 * K) ^ (4 * |E|) * (2 * K) ^ (2 : ℝ) := by
      have h5 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      calc _ ≤ 2 * ((2 * K) ^ (4 * |E|) + (2 * K) ^ (4 * |E|)) :=
            mul_le_mul_of_nonneg_left (add_le_add hA hB) zero_le_two
        _ = (2 * K) ^ (4 * |E|) * 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg h2K.le _)
    refine mul_le_mul (mul_le_mul hΘK hX hX0 (Real.rpow_nonneg h2K.le _)) h4 ?_
      (mul_nonneg (Real.rpow_nonneg h2K.le _)
        (mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hU0.le _)))
    have h6 : 0 ≤ U * m / w ^ 2 := div_nonneg (mul_nonneg hU0.le hm.le) (sq_nonneg _)
    have h7 : 0 ≤ U * (S ^ 2 * m / w ^ 2) / w ^ 2 :=
      div_nonneg (mul_nonneg hU0.le (div_nonneg (mul_nonneg (sq_nonneg _) hm.le)
        (sq_nonneg _))) (sq_nonneg _)
    linarith
  refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2K.le CP)).trans_eq ?_
  rw [Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_add h2K, Real.rpow_add h2K]
  ring

/-- The slopes of one term at a higher moment are polynomial. -/
theorem slope_poly (h : TermSizes β E Cw K U Z S m w) {CP Θ C : ℝ} (hΘ : 1 ≤ Θ) (hCP : 0 ≤ CP) :
    (2 * K) ^ CP * (Θ ^ 2 * U * (2 * K * U) ^ C / (w / √m) ^ 2 * (1 / S + 1 / w) ^ 2) ≤
      (2 * K * U) ^ (CP + 2 * Θ + C + 3) := by
  have h2K : 0 < 2 * K := by linarith [h.one_lt_K]
  have h2K2 : 2 ≤ 2 * K := by linarith [h.one_lt_K]
  have hU := h.one_le_U
  have hU0 : 0 < U := by linarith
  have hKB : 2 * K ≤ 2 * K * U := le_mul_of_one_le_right h2K.le hU
  have hB0 : 0 < 2 * K * U := mul_pos h2K hU0
  have hw := h.width_pos
  have hS0 : 0 < S := by linarith [h.one_le_S]
  have hR := h.one_le_R
  have hw1 : 1 ≤ w := by
    have h1 : 1 ≤ w ^ 2 := hU.trans h.U_le_width
    nlinarith
  have hΘK : Θ ^ 2 ≤ (2 * K * U) ^ (2 * Θ) := by
    have h1 : Θ ≤ (2 * K * U) ^ Θ := (HDHC.le_two_mul_rpow h.one_lt_K hΘ).trans
      (Real.rpow_le_rpow h2K.le hKB (by linarith))
    rw [mul_comm 2 Θ, Real.rpow_mul hB0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hinv : (1 / S + 1 / w) ^ 2 ≤ (2 * K * U) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : 1 / S ≤ 1 := by
      rw [div_le_one hS0]
      exact h.one_le_S
    have h2 : 1 / w ≤ 1 := by
      rw [div_le_one hw]
      exact hw1
    linarith [h2K2.trans hKB]
  have hUB : U ≤ (2 * K * U) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact le_mul_of_one_le_left hU0.le (by linarith)
  have h1 : Θ ^ 2 * U * (2 * K * U) ^ C / (w / √m) ^ 2 ≤ Θ ^ 2 * U * (2 * K * U) ^ C :=
    div_le_self (mul_nonneg (mul_nonneg (sq_nonneg _) hU0.le) (Real.rpow_nonneg hB0.le _))
      (one_le_pow₀ hR)
  have h2 : Θ ^ 2 * U * (2 * K * U) ^ C * (1 / S + 1 / w) ^ 2 ≤
      (2 * K * U) ^ (2 * Θ) * (2 * K * U) ^ (1 : ℝ) * (2 * K * U) ^ C *
        (2 * K * U) ^ (2 : ℝ) :=
    mul_le_mul (mul_le_mul (mul_le_mul hΘK hUB hU0.le (Real.rpow_nonneg hB0.le _)) le_rfl
      (Real.rpow_nonneg hB0.le _)
      (mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hB0.le _))) hinv (sq_nonneg _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hB0.le _))
        (Real.rpow_nonneg hB0.le _))
  have h3 := (mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 / S + 1 / w))).trans h2
  have h4 : (2 * K) ^ CP ≤ (2 * K * U) ^ CP := Real.rpow_le_rpow h2K.le hKB hCP
  refine (mul_le_mul h4 h3 (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hU0.le)
    (Real.rpow_nonneg hB0.le _)) (sq_nonneg _)) (sq_nonneg _))
    (Real.rpow_nonneg hB0.le _)).trans_eq ?_
  rw [show CP + 2 * Θ + C + 3 = CP + (2 * Θ + 1 + C + 2) by ring, Real.rpow_add hB0 CP,
    Real.rpow_add hB0 (2 * Θ + 1 + C), Real.rpow_add hB0 (2 * Θ + 1), Real.rpow_add hB0 (2 * Θ)]

end TermSizes

end HDHC.H8
