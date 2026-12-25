module

public import HDHC.Defs.Walk.Iteration
import HDHC.Proofs.Walk.IterationChoice.Facts

/-!
# The real inequalities of the earlier first time

Helpers of the target `EarlierDecay.Stmt`: the first time `T₀ = U S_U² U^{-δ/3}`, the lengths
`l_{ij} = S_U U^{-δ/4} 2^{(2+s_i)j/6}` and the bounds of the errors of the abstract iteration.
-/

public section

namespace HDHC.K13

variable {K U δ β Sr T₀ : ℝ}

/-- The length `l_{ij}` of the weights, with `σ = s_i`. -/
noncomputable def len (Sr U δ σ : ℝ) (j : ℕ) : ℝ :=
  Sr * U ^ (-(δ / 4)) * 2 ^ ((2 + σ) * j / 6)

theorem len_pos (hSr : 0 < Sr) (hU : 0 < U) (σ : ℝ) (j : ℕ) : 0 < len Sr U δ σ j := by
  unfold len
  positivity

theorem le_firstTime (hU : 1 ≤ U) (hSr1 : 1 ≤ Sr) (hSr : U ^ β ≤ Sr) (hδβ : δ / 3 ≤ β) :
    U ≤ U * Sr ^ 2 * U ^ (-(δ / 3)) := by
  have hU0 : 0 < U := by linarith
  have h1 : U ^ (δ / 3) ≤ Sr ^ 2 := by
    have h2 : U ^ (δ / 3) ≤ U ^ β := Real.rpow_le_rpow_of_exponent_le hU hδβ
    exact h2.trans (hSr.trans (le_self_pow₀ hSr1 two_ne_zero))
  rw [Real.rpow_neg hU0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 hU0.le

theorem firstTime_le {E κ e b : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hSr0 : 0 ≤ Sr)
    (hSr : Sr ≤ (2 * K) ^ (E + κ) * U ^ (β + e)) (hb : b = 2 * (E + κ) + 8) (hE : 0 ≤ E)
    (hκ : 0 ≤ κ) (hβ : β ≤ 3) (he : e ≤ 1 / 2) :
    U * Sr ^ 2 * U ^ (-(δ / 3)) ≤ (2 * K * U) ^ b := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : U ^ (-(δ / 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hU (by linarith)
  have h2 : Sr ^ 2 ≤ (2 * K) ^ (2 * (E + κ)) * U ^ (2 * (β + e)) := by
    refine (pow_le_pow_left₀ hSr0 hSr 2).trans_eq ?_
    rw [mul_pow, mul_comm 2 (E + κ), mul_comm 2 (β + e), Real.rpow_mul h2K0.le,
      Real.rpow_mul hU0.le, Real.rpow_two, Real.rpow_two]
  have h3 : U * U ^ (2 * (β + e)) ≤ U ^ b := by
    have h5 : U * U ^ (2 * (β + e)) = U ^ (1 + 2 * (β + e)) := by
      rw [Real.rpow_add hU0, Real.rpow_one]
    rw [h5]
    exact Real.rpow_le_rpow_of_exponent_le hU (by rw [hb]; linarith)
  have h4 : (2 * K) ^ (2 * (E + κ)) ≤ (2 * K) ^ b :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by rw [hb]; linarith)
  rw [Real.mul_rpow h2K0.le hU0.le]
  refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
  refine (mul_le_mul_of_nonneg_left h2 hU0.le).trans ?_
  refine le_trans (le_of_eq (show _ = (2 * K) ^ (2 * (E + κ)) * (U * U ^ (2 * (β + e))) by
    ring)) ?_
  exact mul_le_mul h4 h3 (by positivity) (by positivity)

/-- The level `Z` is admissible in (8.3) at all the times. -/
theorem shape_cond {CA SZ : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hβ : 1 / 2 ≤ β)
    (hSZ0 : 0 ≤ SZ) (hSZ : SZ ≤ (2 * K) ^ CA * U ^ (-(β * δ)) * Sr) :
    (2 * K) ^ (-(2 * CA)) * (U * SZ ^ 2) ≤ U * Sr ^ 2 * U ^ (-(δ / 3)) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : SZ ^ 2 ≤ (2 * K) ^ (2 * CA) * U ^ (-(δ / 3)) * Sr ^ 2 := by
    refine (pow_le_pow_left₀ hSZ0 hSZ 2).trans ?_
    have e1 : ((2 * K) ^ CA) ^ 2 = (2 * K) ^ (2 * CA) := by
      rw [mul_comm 2 CA, Real.rpow_mul h2K0.le, Real.rpow_two]
    have e2 : (U ^ (-(β * δ))) ^ 2 ≤ U ^ (-(δ / 3)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hU0.le]
      refine Real.rpow_le_rpow_of_exponent_le hU ?_
      nlinarith
    rw [mul_pow, mul_pow, e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity))
      (sq_nonneg _)
  rw [Real.rpow_neg h2K0.le, inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 hU0.le).trans_eq ?_
  ring

theorem le_len {CA SZ C1 σ : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hUbig : (2 * K) ^ C1 ≤ U)
    (hC1 : CA ≤ C1 * δ / 4) (hδ : 0 ≤ δ) (hβ : 1 / 2 ≤ β) (hSr : 0 ≤ Sr) (hσ : 0 ≤ σ)
    (hSZ : SZ ≤ (2 * K) ^ CA * U ^ (-(β * δ)) * Sr) (j : ℕ) : SZ ≤ len Sr U δ σ j := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : (2 * K) ^ CA ≤ U ^ (δ / 4) := by
    refine (Real.rpow_le_rpow_of_exponent_le h2K1 hC1).trans ?_
    rw [show C1 * δ / 4 = C1 * (δ / 4) by ring, Real.rpow_mul h2K0.le]
    exact Real.rpow_le_rpow (by positivity) hUbig (by linarith)
  have h2 : (2 * K) ^ CA * U ^ (-(β * δ)) ≤ U ^ (-(δ / 4)) := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    nlinarith
  refine hSZ.trans ?_
  unfold len
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow one_le_two (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      (by norm_num))))
  rw [mul_comm Sr]
  exact mul_le_mul_of_nonneg_right h2 hSr

theorem len_le_time {σ : ℝ} (hU : 1 ≤ U) (hSr1 : 1 ≤ Sr) (hδ1 : δ ≤ 1)
    (hσ : σ ≤ 1) (hT : T₀ = U * Sr ^ 2 * U ^ (-(δ / 3))) (j : ℕ) :
    len Sr U δ σ j ≤ 2 ^ j * T₀ := by
  have hU0 : 0 < U := by linarith
  have hSr0 : 0 ≤ Sr := by linarith
  have h2 : (2 : ℝ) ^ ((2 + σ) * j / 6) ≤ 2 ^ j := by
    rw [← Real.rpow_natCast 2 j]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h3 := mul_le_mul_of_nonneg_right (show 2 + σ ≤ 3 by linarith)
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have h5 : Sr * U ^ (-(δ / 4)) ≤ T₀ := by
    have h6 : U ^ (-(δ / 4)) ≤ U * U ^ (-(δ / 3)) := by
      have e : U * U ^ (-(δ / 3)) = U ^ (1 + -(δ / 3)) := by
        rw [Real.rpow_add hU0, Real.rpow_one]
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    rw [hT]
    refine (mul_le_mul_of_nonneg_left h6 hSr0).trans ?_
    have h7 : Sr ≤ Sr ^ 2 := le_self_pow₀ hSr1 two_ne_zero
    refine le_trans (mul_le_mul_of_nonneg_right h7 (by positivity)) (le_of_eq ?_)
    ring
  have h0 : 0 ≤ T₀ := by
    rw [hT]
    positivity
  unfold len
  rw [mul_comm (2 ^ j)]
  exact mul_le_mul h5 h2 (by positivity) h0

/-- The box of the weights at the time `T_j` or `T_{j+1}` satisfies the condition of (6.4). -/
theorem box_cond {κ σ : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hSr1 : 1 ≤ Sr) (hδ1 : δ ≤ 1)
    (hκ : 0 ≤ κ) (hσ : σ ≤ 1) (hT : T₀ = U * Sr ^ 2 * U ^ (-(δ / 3))) (hT1 : 1 ≤ T₀)
    {j j' : ℕ} (hj : j' ≤ j + 1) :
    2 * (⌈len Sr U δ σ j' * ((2 * K) ^ (κ / 2) * √U)⌉₊ : ℝ) + 1 ≤
      (2 * K) ^ (κ + 5) * (2 ^ j * T₀) := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hSr0 : 0 < Sr := by linarith
  have hlup : len Sr U δ σ j' ≤ 2 * (Sr * U ^ (-(δ / 4))) * 2 ^ j := by
    have h1 : (2 : ℝ) ^ ((2 + σ) * j' / 6) ≤ 2 * 2 ^ j := by
      rw [← pow_succ', ← Real.rpow_natCast 2 (j + 1)]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h2 : (j' : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      have h3 := mul_le_mul_of_nonneg_right (show 2 + σ ≤ 3 by linarith)
        (Nat.cast_nonneg j' : (0 : ℝ) ≤ j')
      have h4 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
      linarith
    unfold len
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (2 * K) ^ (κ / 2) * √U := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ]
  have h2 : Sr * U ^ (-(δ / 4)) * √U ≤ T₀ := by
    have h4 : U ^ (-(δ / 4)) ≤ √U * U ^ (-(δ / 3)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    have h3 : U ^ (-(δ / 4)) ≤ √U * Sr * U ^ (-(δ / 3)) :=
      h4.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) hSr1) (by positivity))
    refine le_trans (le_of_eq (show _ = Sr * √U * U ^ (-(δ / 4)) by ring)) ?_
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    have e1 : √U * √U = U := Real.mul_self_sqrt hU0.le
    rw [hT]
    linear_combination (Sr ^ 2 * U ^ (-(δ / 3))) * e1
  have h1 : len Sr U δ σ j' * τ ≤ 2 * (2 * K) ^ (κ / 2) * (2 ^ j * T₀) := by
    refine (mul_le_mul_of_nonneg_right hlup hτ0).trans ?_
    rw [hτ]
    refine le_trans (le_of_eq (show _ =
      2 * (2 * K) ^ (κ / 2) * (2 ^ j * (Sr * U ^ (-(δ / 4)) * √U)) by ring)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
      (by positivity)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ j * T₀ := ⟨_, rfl⟩
  rw [← ht] at h1 ⊢
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hT1
  have h5 : (⌈len Sr U δ σ j' * τ⌉₊ : ℝ) ≤ len Sr U δ σ j' * τ + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (len_pos hSr0 hU0 _ _).le hτ0)).le
  have h6 : 1 ≤ (2 * K) ^ (κ / 2) * t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K1 (by linarith)) ht1
  have h7 : (7 : ℝ) ≤ (2 * K) ^ (3 : ℝ) :=
    le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) h2K (by norm_num : (0 : ℝ) ≤ 3))
  have h8 : (2 * K) ^ (3 : ℝ) * (2 * K) ^ (κ / 2) ≤ (2 * K) ^ (κ + 5) := by
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h9 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ (2 * K) ^ (κ / 2) * t by linarith)
  have h10 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ t by linarith)
  calc 2 * (⌈len Sr U δ σ j' * τ⌉₊ : ℝ) + 1 ≤ 7 * ((2 * K) ^ (κ / 2) * t) := by linarith
    _ ≤ (2 * K) ^ (3 : ℝ) * ((2 * K) ^ (κ / 2) * t) := h9
    _ ≤ (2 * K) ^ (κ + 5) * t := by linear_combination h10

private theorem len_pow (hU : 0 ≤ U) (σ : ℝ) (j k : ℕ) :
    len Sr U δ σ j ^ k = Sr ^ k * U ^ (-(δ / 4) * k) * 2 ^ ((2 + σ) * j / 6 * k) := by
  unfold len
  rw [mul_pow, mul_pow, Real.rpow_mul_natCast hU, Real.rpow_mul_natCast zero_le_two]

/-- The value of the oscillation error. -/
theorem osc_value {σ : ℝ} (hU : 0 < U) (hSr : 0 < Sr) (hT : T₀ = U * Sr ^ 2 * U ^ (-(δ / 3)))
    (j : ℕ) :
    U * len Sr U δ σ j ^ 2 * 2 ^ (-(σ * j)) / (2 ^ j * T₀) =
      U ^ (-(δ / 6)) * 2 ^ (-((1 + 2 * σ) * j / 3)) := by
  have htime : (2 : ℝ) ^ j * T₀ = 2 ^ (j : ℝ) * (U * Sr ^ 2 * U ^ (-(δ / 3))) := by
    rw [hT, Real.rpow_natCast]
  have ht0 : (0 : ℝ) < 2 ^ j * T₀ := by
    rw [htime]
    positivity
  have e1 : U ^ (-(δ / 4) * ((2 : ℕ) : ℝ)) = U ^ (-(δ / 6)) * U ^ (-(δ / 3)) := by
    rw [← Real.rpow_add hU]
    congr 1
    push_cast
    ring
  have e2 : (2 : ℝ) ^ ((2 + σ) * j / 6 * ((2 : ℕ) : ℝ)) * 2 ^ (-(σ * j)) =
      2 ^ (-((1 + 2 * σ) * j / 3)) * 2 ^ (j : ℝ) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  rw [div_eq_iff ht0.ne', len_pow hU.le, htime, e1]
  linear_combination (U * Sr ^ 2 * (U ^ (-(δ / 6)) * U ^ (-(δ / 3)))) * e2

/-- The bound of the variance error, by the determinant bound and C1a.5. -/
theorem var_value {σ m D cD : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hSr : 0 < Sr)
    (hT : T₀ = U * Sr ^ 2 * U ^ (-(δ / 3))) (hD : 0 < D) (hδβ : δ ≤ (2 * β - 1) / 20)
    (hδ : 0 ≤ δ) (hdet : (2 * K) ^ (-cD) * U ^ (-(δ / 2)) * √m ≤ D)
    (hC1a : U ^ (2 * β + 1 / 2) ≤ Sr ^ 2 * √m) (j : ℕ) :
    √U * (2 ^ j * T₀) / (len Sr U δ σ j ^ 4 * D) ≤
      (2 * K) ^ cD * (U ^ (-(δ / 6)) * 2 ^ (-((1 + 2 * σ) * j / 3))) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-((1 + 2 * σ) * j / 3)) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  rw [← hP]
  have hl4 : 0 < len Sr U δ σ j ^ 4 := pow_pos (len_pos hSr hU0 _ _) 4
  rw [div_le_iff₀ (mul_pos hl4 hD)]
  have hm0 : 0 ≤ √m := Real.sqrt_nonneg _
  have h1 : U ^ (-(δ / 2)) * √m ≤ (2 * K) ^ cD * D := by
    have h2 := mul_le_mul_of_nonneg_left hdet (show (0 : ℝ) ≤ (2 * K) ^ cD by positivity)
    have e1 : (2 * K) ^ cD * (2 * K) ^ (-cD) = 1 := by
      rw [← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero]
    rwa [← mul_assoc, ← mul_assoc, e1, one_mul] at h2
  refine le_trans ?_ (le_of_eq (show
    (U ^ (-(δ / 6)) * P * len Sr U δ σ j ^ 4) * ((2 * K) ^ cD * D) = _ by ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hPj : P * 2 ^ ((2 + σ) * j / 6 * ((4 : ℕ) : ℝ)) = 2 ^ (j : ℝ) := by
    rw [hP, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have hUpow : U ^ (3 / 2 - δ / 3) ≤
      U ^ (-(δ / 6) + -(δ / 4) * ((4 : ℕ) : ℝ) + -(δ / 2)) * U ^ (2 * β + 1 / 2) := by
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    push_cast
    linarith
  have hLHS : √U * (2 ^ j * T₀) = 2 ^ (j : ℝ) * Sr ^ 2 * U ^ (3 / 2 - δ / 3) := by
    have e1 : U ^ (3 / 2 - δ / 3) = √U * U * U ^ (-(δ / 3)) := by
      rw [show (3 / 2 - δ / 3 : ℝ) = 1 / 2 + 1 + -(δ / 3) by ring, Real.rpow_add hU0,
        Real.rpow_add hU0, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hT, e1, Real.rpow_natCast]
    ring
  have hRHS : U ^ (-(δ / 6)) * P * len Sr U δ σ j ^ 4 * (U ^ (-(δ / 2)) * √m) =
      2 ^ (j : ℝ) * Sr ^ 2 * (U ^ (-(δ / 6) + -(δ / 4) * ((4 : ℕ) : ℝ) + -(δ / 2)) *
        (Sr ^ 2 * √m)) := by
    rw [len_pow hU0.le, ← hPj, Real.rpow_add hU0, Real.rpow_add hU0]
    ring
  rw [hLHS, hRHS]
  exact mul_le_mul_of_nonneg_left (hUpow.trans
    (mul_le_mul_of_nonneg_left hC1a (by positivity))) (by positivity)

/-- The loss `T_j^{δ'}` is absorbed by the gaps of the exponents and by `U^{-δ/12}`. -/
theorem time_pow_le {δ' b σ σ' : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hT1 : 0 ≤ T₀)
    (hTb : T₀ ≤ (2 * K * U) ^ b) (hδ' : 0 ≤ δ') (hδ'b : b * δ' ≤ δ / 12)
    (hδ1 : δ ≤ 1) (hgap : σ' + δ' ≤ (1 + 2 * σ) / 3) (j : ℕ) :
    (2 ^ j * T₀) ^ δ' * U ^ (-(δ / 6)) * 2 ^ (-((1 + 2 * σ) * j / 3)) ≤
      2 * K * U ^ (-(δ / 12)) * 2 ^ (-(σ' * j)) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : (2 ^ j * T₀) ^ δ' = 2 ^ ((j : ℝ) * δ') * T₀ ^ δ' := by
    rw [Real.mul_rpow (by positivity) hT1, ← Real.rpow_natCast 2 j,
      ← Real.rpow_mul zero_le_two]
  have h2 : T₀ ^ δ' ≤ 2 * K * U ^ (δ / 12) := by
    refine (Real.rpow_le_rpow hT1 hTb hδ').trans ?_
    rw [← Real.rpow_mul (by positivity), Real.mul_rpow h2K0.le hU0.le]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hU hδ'b) (by positivity) h2K0.le
    conv_rhs => rw [← Real.rpow_one (2 * K)]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h3 : (2 : ℝ) ^ ((j : ℝ) * δ') * 2 ^ (-((1 + 2 * σ) * j / 3)) ≤ 2 ^ (-(σ' * j)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h6 := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linear_combination h6
  have h7 : U ^ (δ / 12) * U ^ (-(δ / 6)) = U ^ (-(δ / 12)) := by
    rw [← Real.rpow_add hU0]
    congr 1
    ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-((1 + 2 * σ) * j / 3)) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  rw [← hP] at h3 ⊢
  rw [h1]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)) hP0.le) ?_
  refine le_trans (le_of_eq (show _ = 2 * K * (U ^ (δ / 12) * U ^ (-(δ / 6))) *
    (2 ^ ((j : ℝ) * δ') * P) by ring)) ?_
  rw [h7]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem const_le {cO cY : ℝ} (hK : 1 ≤ K) (hcO : 0 ≤ cO) (hcY : 0 ≤ cY) :
    ((2 * K) ^ cO + 4 * (2 * K) ^ cY) * (2 * K) ≤ (2 * K) ^ (cO + cY + 4) := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h1 : (2 * K) ^ cO ≤ (2 * K) ^ (cO + cY) :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h2 : (2 * K) ^ cY ≤ (2 * K) ^ (cO + cY) :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h3 : (5 : ℝ) ≤ (2 * K) ^ (3 : ℝ) :=
    le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) h2K (by norm_num : (0 : ℝ) ≤ 3))
  have e1 : (2 * K) ^ (cO + cY + 4) = (2 * K) ^ (cO + cY) * (2 * K) ^ (3 : ℝ) * (2 * K) := by
    rw [show cO + cY + 4 = cO + cY + 3 + 1 by ring, Real.rpow_add h2K0, Real.rpow_add h2K0,
      Real.rpow_one]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ h2K0.le
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (2 * K) ^ (cO + cY) by positivity)
  linarith

/-- (SMALL): for `U ≥ (2K)^{C₁}` the error `η` is small. -/
theorem small_bound {cη C1 Kmax ϑ : ℝ} (hK : 1 ≤ K) (hKmax : 0 ≤ Kmax)
    (hϑ : 0 < ϑ) (hUbig : (2 * K) ^ C1 ≤ U) (hδ : 0 ≤ δ) (hC1 : cη + Kmax / ϑ ≤ C1 * δ / 12) :
    Kmax * ((2 * K) ^ cη * U ^ (-(δ / 12))) ≤ ϑ := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h1 : (2 * K) ^ cη * U ^ (-(δ / 12)) ≤ (2 * K) ^ (-(Kmax / ϑ)) := by
    have h2 : U ^ (-(δ / 12)) ≤ (2 * K) ^ (-(C1 * δ / 12)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hUbig (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul h2K0.le]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h3 : (2 * K) ^ (-(Kmax / ϑ)) ≤ 2 ^ (-(Kmax / ϑ)) :=
    Real.rpow_le_rpow_of_nonpos two_pos h2K (neg_nonpos.2 (div_nonneg hKmax hϑ.le))
  have h4 : Kmax ≤ ϑ * 2 ^ (Kmax / ϑ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hϑ).1 (W9.self_le_two_rpow _)
  refine (mul_le_mul_of_nonneg_left (h1.trans h3) hKmax).trans ?_
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h4

end HDHC.K13
