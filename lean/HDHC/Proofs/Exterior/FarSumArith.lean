module

public import HDHC.Proofs.Exterior.FarSumBasic

/-!
# The exponents of the far sum

The inequalities between real numbers which show that the bounds for the far sum are smaller than
every negative power of the level.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace FarSum

/-- The inverse of the volume of the test is at most a power of `2K`. -/
theorem inv_testVol_le {κ U t V vol CT : ℝ} (hκ : 1 ≤ κ) (hU : 1 ≤ U) (hV : 0 < V)
    (hCT : 0 ≤ CT) (h1 : vol ≤ κ ^ CT * U ^ (2 * Exterior.alp + 4 * Exterior.eta) * V)
    (h2 : t ≤ κ ^ CT * U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) * vol)
    (h3 : U ^ (2 + Exterior.alp) ≤ t) : V⁻¹ ≤ κ ^ (2 * CT) * min 1 V⁻¹ := by
  have hκ0 : 0 < κ := by linarith
  have hU0 : 0 < U := by linarith
  have h4 : U ^ (2 + Exterior.alp) ≤ κ ^ (2 * CT) *
      U ^ (-(1 / 2) + Exterior.alp + Exterior.the / 2 + 4 * Exterior.eta) * V := by
    refine h3.trans (h2.trans ?_)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [two_mul CT, Real.rpow_add hκ0,
      show -(1 / 2) + Exterior.alp + Exterior.the / 2 + 4 * Exterior.eta =
        (-(1 / 2) - Exterior.alp + Exterior.the / 2) +
          (2 * Exterior.alp + 4 * Exterior.eta) by ring,
      Real.rpow_add hU0 (-(1 / 2) - Exterior.alp + Exterior.the / 2)]
    ring
  have h5 : U ^ (-(1 / 2) + Exterior.alp + Exterior.the / 2 + 4 * Exterior.eta) ≤
      U ^ (2 + Exterior.alp) :=
    Real.rpow_le_rpow_of_exponent_le hU
      (by norm_num [Exterior.alp, Exterior.the, Exterior.eta])
  have h6 : 1 ≤ κ ^ (2 * CT) * V := by
    have h7 : 0 < U ^ (-(1 / 2) + Exterior.alp + Exterior.the / 2 + 4 * Exterior.eta) :=
      Real.rpow_pos_of_pos hU0 _
    refine le_of_mul_le_mul_left ?_ h7
    rw [mul_one]
    exact (h5.trans h4).trans_eq (by ring)
  have h8 : 1 ≤ κ ^ (2 * CT) := Real.one_le_rpow hκ (by positivity)
  have h9 : V⁻¹ ≤ κ ^ (2 * CT) := by
    rw [inv_eq_one_div, div_le_iff₀ hV]
    exact h6
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  exact le_min h9 (le_mul_of_one_le_left (inv_nonneg.2 hV.le) h8)

/-- The exponent of the sum of the costs. -/
theorem cost_arith {κ U t r Λ μ W C CT Mw P0 j cA : ℝ} {J p N : ℕ} (hκ : 2 ≤ κ) (hU : 1 ≤ U)
    (ht0 : 0 ≤ t) (htU : t ≤ 2 * U ^ 3) (hr : U ^ 5 ≤ r) (hΛ : 0 ≤ Λ) (hcA : 0 ≤ cA)
    (hW0 : 0 ≤ W) (hμ0 : 0 ≤ μ) (hWμ : W ≤ κ ^ (2 * CT) * μ) (hp : 4 + 3 * J + ⌈j⌉₊ ≤ 5 * p)
    (hC : max (cA * 512 * Λ * (N : ℝ) ^ 2) 1 + (3 * J : ℕ) + (Mw + P0 + 2 * CT) ≤ C) :
    cA * t * (4 * t) ^ J * N * (256 * (r ^ p)⁻¹ * Λ * (N * κ ^ Mw) * (κ ^ P0 * U * W)) ≤
      κ ^ C * U ^ (-j) * μ := by
  have hκ0 : 0 < κ := by linarith
  have hU0 : 0 < U := by linarith
  have hr0 : 0 < r := (pow_pos hU0 5).trans_le hr
  have htJ : t * (4 * t) ^ J ≤ 2 * 2 ^ (3 * J) * U ^ (3 + 3 * J) := by
    have h1 : 4 * t ≤ 2 ^ 3 * U ^ 3 := by linarith
    refine (mul_le_mul htU (pow_le_pow_left₀ (by positivity) h1 J) (by positivity)
      (by positivity)).trans_eq ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
    ring
  have hrp : (r ^ p)⁻¹ ≤ (U ^ (5 * p))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hr p
  have hUe : U ^ (3 + 3 * J) * U * (U ^ (5 * p))⁻¹ =
      U ^ (((4 + 3 * J : ℕ) : ℝ) - ((5 * p : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hU0, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv,
      show 4 + 3 * J = 3 + 3 * J + 1 by omega, pow_succ]
  have hexp : ((4 + 3 * J : ℕ) : ℝ) - ((5 * p : ℕ) : ℝ) ≤ -j := by
    have h2 : ((4 + 3 * J + ⌈j⌉₊ : ℕ) : ℝ) ≤ ((5 * p : ℕ) : ℝ) := Nat.cast_le.2 hp
    have h3 : j ≤ (⌈j⌉₊ : ℝ) := Nat.le_ceil j
    rw [Nat.cast_add] at h2
    linarith
  set Kc : ℝ := cA * 512 * Λ * (N : ℝ) ^ 2 with hKc
  have habs := absorb (κ := κ) (U := U) (Kc := Kc) (M := Mw + P0 + 2 * CT) (C := C)
    (e := ((4 + 3 * J : ℕ) : ℝ) - ((5 * p : ℕ) : ℝ)) (j := j) (N := 3 * J) hκ hU hC hexp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right habs hμ0)
  have e0 : cA * t * (4 * t) ^ J * N * (256 * (r ^ p)⁻¹ * Λ * (N * κ ^ Mw) * (κ ^ P0 * U * W)) =
      (cA * 256 * Λ * (N : ℝ) ^ 2 * (κ ^ Mw * κ ^ P0) * U) * (t * (4 * t) ^ J) *
        (r ^ p)⁻¹ * W := by ring
  rw [e0]
  have h1 : 0 ≤ cA * 256 * Λ * (N : ℝ) ^ 2 * (κ ^ Mw * κ ^ P0) * U := by positivity
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htJ h1) hrp (by positivity)
    (mul_nonneg h1 (by positivity))) hWμ hW0
    (mul_nonneg (mul_nonneg h1 (by positivity)) (by positivity))).trans_eq ?_
  rw [← hUe, hKc, Real.rpow_add hκ0, Real.rpow_add hκ0]
  ring

/-- The square of the bound of the datum. -/
theorem datumBound_sq_le {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)
    (hU : 1 ≤ D.F.U) (ht : 0 ≤ D.t) (htU : D.t ≤ 2 * D.F.U ^ 3) :
    D.datumBound ^ 2 ≤ 8 * D.F.U ^ 4 := by
  have hU0 : 0 < D.F.U := by linarith
  have h1 : D.datumBound ^ 2 = 4 * D.F.U ^ (4 * Exterior.tau) * D.t := by
    unfold ThinData.datumBound
    rw [mul_pow, mul_pow, Real.sq_sqrt ht, ← Real.rpow_mul_natCast hU0.le]
    push_cast
    ring_nf
  have h2 : D.F.U ^ (4 * Exterior.tau) ≤ D.F.U := by
    conv_rhs => rw [← Real.rpow_one D.F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.tau, Exterior.alp])
  rw [h1]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) htU ht (by positivity)).trans_eq
    ?_
  ring

/-- The exponent of the sum of the energies. -/
theorem energy_arith {κ U t r Λ b c₁ cr C Mw Mc j : ℝ} {J p N Nb Nk : ℕ} (hκ : 2 ≤ κ)
    (hU : 1 ≤ U) (ht0 : 0 ≤ t) (htU : t ≤ 2 * U ^ 3) (hr : U ^ 5 ≤ r) (hΛ : 0 ≤ Λ)
    (hc₁ : 0 ≤ c₁) (hb : b ^ 2 ≤ 8 * U ^ 4) (hp : 4 + 6 * J + ⌈j⌉₊ ≤ 5 * p)
    (hC : max (2 * c₁ * 8 * cr ^ 2 * 256 * Λ * (N : ℝ) ^ 2 * Nb * Nk) 1 + (6 * J : ℕ) +
      (Mw + Mc) ≤ C) :
    2 * c₁ * b ^ 2 * cr ^ 2 * t ^ (2 * J) * 4 ^ (2 * J) *
        (256 * (r ^ p)⁻¹ * Λ * (N * κ ^ Mw * (N * (Nb * (Nk * κ ^ Mc))))) ≤
      κ ^ C * U ^ (-j) := by
  have hκ0 : 0 < κ := by linarith
  have hU0 : 0 < U := by linarith
  have hr0 : 0 < r := (pow_pos hU0 5).trans_le hr
  have htJ : t ^ (2 * J) ≤ 2 ^ (2 * J) * U ^ (6 * J) := by
    refine (pow_le_pow_left₀ ht0 htU (2 * J)).trans_eq ?_
    rw [mul_pow, ← pow_mul, show 3 * (2 * J) = 6 * J by omega]
  have hrp : (r ^ p)⁻¹ ≤ (U ^ (5 * p))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hr p
  have hUe : U ^ 4 * U ^ (6 * J) * (U ^ (5 * p))⁻¹ =
      U ^ (((4 + 6 * J : ℕ) : ℝ) - ((5 * p : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hU0, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, pow_add]
  have hexp : ((4 + 6 * J : ℕ) : ℝ) - ((5 * p : ℕ) : ℝ) ≤ -j := by
    have h2 : ((4 + 6 * J + ⌈j⌉₊ : ℕ) : ℝ) ≤ ((5 * p : ℕ) : ℝ) := Nat.cast_le.2 hp
    have h3 : j ≤ (⌈j⌉₊ : ℝ) := Nat.le_ceil j
    rw [Nat.cast_add] at h2
    linarith
  set Ke : ℝ := 2 * c₁ * 8 * cr ^ 2 * 256 * Λ * (N : ℝ) ^ 2 * Nb * Nk with hKe
  have habs := absorb (κ := κ) (U := U) (Kc := Ke) (M := Mw + Mc) (C := C)
    (e := ((4 + 6 * J : ℕ) : ℝ) - ((5 * p : ℕ) : ℝ)) (j := j) (N := 6 * J) hκ hU hC hexp
  have e0 : 2 * c₁ * b ^ 2 * cr ^ 2 * t ^ (2 * J) * 4 ^ (2 * J) *
        (256 * (r ^ p)⁻¹ * Λ * (N * κ ^ Mw * (N * (Nb * (Nk * κ ^ Mc))))) =
      (2 * c₁ * cr ^ 2 * 4 ^ (2 * J) * 256 * Λ * (N : ℝ) ^ 2 * Nb * Nk * (κ ^ Mw * κ ^ Mc)) *
        b ^ 2 * t ^ (2 * J) * (r ^ p)⁻¹ := by ring
  rw [e0]
  have h1 : 0 ≤ 2 * c₁ * cr ^ 2 * 4 ^ (2 * J) * 256 * Λ * (N : ℝ) ^ 2 * Nb * Nk *
      (κ ^ Mw * κ ^ Mc) := by positivity
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb h1) htJ (by positivity)
    (mul_nonneg h1 (by positivity))) hrp (by positivity)
    (mul_nonneg (mul_nonneg h1 (by positivity)) (by positivity))).trans (le_trans ?_ habs)
  have e4 : (4 : ℝ) ^ (2 * J) * 2 ^ (2 * J) = 2 ^ (6 * J) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  refine le_of_eq ?_
  rw [← hUe, ← e4, hKe, Real.rpow_add hκ0]
  ring

/-- The radius of the far region is large compared with all the numbers that the cells outside
it have to beat. -/
theorem far_radius {κ U r₁ CD cA : ℝ} {N ρ k : ℕ} (hκ2 : 2 ≤ κ) (hU : 1 ≤ U) (hCD0 : 0 ≤ CD)
    (hN : N = 8 + 4 * (ρ + 404 + k) + 2 * ⌈cA⌉₊) (hr₁ : κ ^ (CD + N) * U ^ (5 : ℝ) ≤ r₁) :
    U ^ 5 ≤ r₁ ∧ 4 * (κ ^ CD * U ^ 3) ≤ r₁ ∧ 4 * ((ρ : ℝ) + 404) ≤ r₁ ∧ 2 * cA ≤ r₁ ∧
      8 ≤ r₁ := by
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hU0 : 0 < U := by linarith
  have hU5 : U ^ (5 : ℝ) = U ^ 5 := by
    rw [← Real.rpow_natCast U 5]
    norm_num
  have hN2 : (N : ℝ) ≤ κ ^ N :=
    (Nat.cast_le.2 (Nat.lt_two_pow_self (n := N)).le).trans
      (by push_cast; exact pow_le_pow_left₀ zero_le_two hκ2 N)
  have hCD1 : 1 ≤ κ ^ CD := Real.one_le_rpow hκ1 hCD0
  have hr₁' : κ ^ CD * κ ^ N * U ^ 5 ≤ r₁ := by
    rw [Real.rpow_add hκ0, Real.rpow_natCast, hU5] at hr₁
    exact hr₁
  have hU51 : 1 ≤ U ^ 5 := one_le_pow₀ hU
  have hr₁N : (N : ℝ) ≤ r₁ := by
    refine hN2.trans (le_trans ?_ hr₁')
    exact (le_mul_of_one_le_left (by positivity) hCD1).trans
      (le_mul_of_one_le_right (by positivity) hU51)
  have hr₁5 : U ^ 5 ≤ r₁ := by
    refine le_trans (le_mul_of_one_le_left (by positivity) ?_) hr₁'
    exact one_le_mul_of_one_le_of_one_le hCD1 (one_le_pow₀ hκ1)
  have hN8 : 8 ≤ (N : ℝ) := by exact_mod_cast (by omega : 8 ≤ N)
  have hr₁D : 4 * (κ ^ CD * U ^ 3) ≤ r₁ := by
    refine le_trans ?_ hr₁'
    have h1 : 4 ≤ κ ^ N := by linarith
    have h2 : U ^ 3 ≤ U ^ 5 := pow_le_pow_right₀ hU (by norm_num)
    calc 4 * (κ ^ CD * U ^ 3) = κ ^ CD * 4 * U ^ 3 := by ring
      _ ≤ κ ^ CD * κ ^ N * U ^ 5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
          (by positivity)
  have hr₁ρ : 4 * ((ρ : ℝ) + 404) ≤ r₁ := by
    refine le_trans ?_ hr₁N
    exact_mod_cast (by omega : 4 * (ρ + 404) ≤ N)
  have hr₁A : 2 * cA ≤ r₁ := by
    refine le_trans ?_ hr₁N
    have h1 : cA ≤ (⌈cA⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 * (⌈cA⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * ⌈cA⌉₊ ≤ N)
    linarith
  have hr₁8 : 8 ≤ r₁ := hN8.trans hr₁N
  exact ⟨hr₁5, hr₁D, hr₁ρ, hr₁A, hr₁8⟩

end FarSum

end HDHC.ExtE
