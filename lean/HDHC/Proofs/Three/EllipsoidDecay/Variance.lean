module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Proofs.Three.EllipsoidDecay.Exponents

/-!
# The variance bound of the first time

Helpers for `EllipsoidDecay.Stmt`: for `t ≤ (2KU)^P` the variance bound at finite time, and for
larger `t` the bound (6.4) of `MassVariance`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.EllDecay

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

private theorem two_sides {X Y x : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hx : x ≤ X * Y) :
    2 * (⌈x⌉ : ℝ) + 1 ≤ 5 * (X * Y) := by
  have h1 := (Int.ceil_lt_add_one x).le
  have h2 : 1 ≤ X * Y := one_le_mul_of_one_le_of_one_le hX hY
  linarith

/-- (VAR) for one weight `π` with support in the box of side `⌈l (2K)^{κ_g} √U⌉`. -/
theorem var_bound (W : WalkEnv d n S) (p : Vec d) {K U R T₀ κ κg e s' δ δ' b P Kv detA cv cT C t :
    ℝ} {j : ℕ} (hd : 3 ≤ d) (hK : 1 < K) (hU : 1 ≤ U) (hR : 1 ≤ R) (hκ : 0 ≤ κ)
    (hκg : 0 ≤ κg) (hδ : 0 ≤ δ) (hT : U * R ^ 2 * U ^ κ ≤ T₀)
    (hT' : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) (hTb : T₀ ≤ (2 * K) ^ b * U ^ b) (hP : 3 / 2 ≤ (P - b) * δ)
    (hP1 : 2 * κg + 8 ≤ P) (hbδ : b * δ ≤ κ / 16) (hPδ : P * δ' ≤ κ / 16)
    (ha : 2 * δ + 1 - e * d ≤ -s') (ha' : 1 - e * d ≤ -s')
    (hdet : (2 * K) ^ (-(κg * d)) ≤ detA) (hKv : 0 ≤ Kv)
    (hCs : cT + P * δ' + 16 * Kv ≤ C) (hCl : cv + κg * d + b * δ + 16 * Kv ≤ C)
    (hUl : U * (R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ 2 ≤ 2 ^ j * T₀)
    (hMV : ∀ (t : ℝ) (r : (Fin d → ℤ) → ℝ) (lo hi : Fin d → ℤ), U ≤ t →
      (∀ i, ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ (κg + 4) * t) →
      (∀ z ∉ Finset.Icc lo hi, r z = 0) →
      evariance (W.massAverage p t r) W.law ≤
        lossFactor K t cv δ * ENNReal.ofReal (√U * t ^ 2 * ∑ z ∈ Finset.Icc lo hi, r z ^ 2) *
          W.slopeEnergy p t)
    (hTV : ∀ t : ℝ, U * R ^ 2 ≤ t → t ≤ (2 * K * U) ^ P →
      ∀ (r : (Fin d → ℤ) → ℝ) (lo hi : Fin d → ℤ),
      (∀ i, ((hi i : ℝ) - lo i + 1) ≤ (2 * K * U) ^ P) → (∀ z ∉ Finset.Icc lo hi, r z = 0) →
      evariance (W.massAverage p t r) W.law ≤
        lossFactor K ((2 * K * U) ^ P) cT δ' * ENNReal.ofReal
          (t * (∑ z ∈ Finset.Icc lo hi, r z ^ 2) * (R ^ d * detA * (t / (U * R ^ 2)))) *
          W.slopeEnergy p t)
    (π : (Fin d → ℤ) → ℝ)
    (hsupp : ∀ z ∉ Finset.Icc
      (fun _ : Fin d => -⌈R * U ^ (7 * κ / 16) * 2 ^ (e * j) * ((2 * K) ^ κg * √U)⌉)
      (fun _ : Fin d => ⌈R * U ^ (7 * κ / 16) * 2 ^ (e * j) * ((2 * K) ^ κg * √U)⌉), π z = 0)
    (hsum : ∑ z ∈ Finset.Icc
      (fun _ : Fin d => -⌈R * U ^ (7 * κ / 16) * 2 ^ (e * j) * ((2 * K) ^ κg * √U)⌉)
      (fun _ : Fin d => ⌈R * U ^ (7 * κ / 16) * 2 ^ (e * j) * ((2 * K) ^ κg * √U)⌉), π z ^ 2 ≤
        Kv / ((R * U ^ (7 * κ / 16) * 2 ^ (e * j)) ^ d * detA))
    (hTt : T₀ ≤ t) (htt' : t ≤ 2 ^ j * T₀) (htt2 : 2 ^ j * T₀ ≤ 2 * t) :
    ENNReal.ofReal (2 ^ j * T₀)⁻¹ * W.averageVar p π t ≤
      ENNReal.ofReal ((2 * K) ^ C * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) / 8) *
        W.slopeEnergy p t := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T₀ := lt_of_lt_of_le
    (mul_pos (mul_pos hU0 (pow_pos hR0 2)) (Real.rpow_pos_of_pos hU0 _)) hT
  have hUR : U * R ^ 2 ≤ T₀ :=
    (le_mul_of_one_le_right (mul_nonneg hU0.le (sq_nonneg _))
      (Real.one_le_rpow hU hκ)).trans hT
  have hUT : U ≤ T₀ := (le_mul_of_one_le_right hU0.le (one_le_pow₀ hR)).trans hUR
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have ht0 : 0 < t := lt_of_lt_of_le hT0 hTt
  have ht'0 : (0 : ℝ) < 2 ^ j * T₀ := mul_pos (pow_pos two_pos j) hT0
  have ht'1 : (1 : ℝ) ≤ 2 ^ j * T₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hT1
  have hUt : U ≤ t := hUT.trans hTt
  set l := R * U ^ (7 * κ / 16) * 2 ^ (e * j) with hl
  have hl0 : 0 < l :=
    mul_pos (mul_pos hR0 (Real.rpow_pos_of_pos hU0 _)) (Real.rpow_pos_of_pos two_pos _)
  clear_value l
  -- the sides of the box
  have h3 : 1 ≤ √(2 ^ j * T₀) := by rwa [Real.one_le_sqrt]
  have h4 : 1 ≤ (2 * K) ^ κg := Real.one_le_rpow h2K1 hκg
  have h2 : l * √U ≤ √(2 ^ j * T₀) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hU0.le, mul_comm]
    exact hUl
  have h6 : l * ((2 * K) ^ κg * √U) ≤ (2 * K) ^ κg * √(2 ^ j * T₀) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h2K0.le _)
  have h5 : (5 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
    refine le_trans (show (5 : ℝ) ≤ 2 ^ (3 : ℝ) by norm_num) ?_
    exact Real.rpow_le_rpow zero_le_two h2K (by norm_num)
  have hside : ∀ _k : Fin d,
      ((⌈l * ((2 * K) ^ κg * √U)⌉ : ℤ) : ℝ) - ((-⌈l * ((2 * K) ^ κg * √U)⌉ : ℤ) : ℝ) + 1 ≤
        (2 * K) ^ (κg + 3) * √(2 ^ j * T₀) := by
    intro _
    have h7 := two_sides h4 h3 h6
    rw [Real.rpow_add h2K0]
    refine le_trans (le_of_eq_of_le ?_ h7) ?_
    · push_cast
      ring
    · have h9 := mul_le_mul_of_nonneg_right h5
        (show (0 : ℝ) ≤ (2 * K) ^ κg * √(2 ^ j * T₀) from
          mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.sqrt_nonneg _))
      linear_combination h9
  have hsq : √(2 ^ j * T₀) ≤ 2 * √t := by
    rw [Real.sqrt_le_left (mul_nonneg zero_le_two (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt ht0.le]
    linarith
  generalize hRn : ⌈l * ((2 * K) ^ κg * √U)⌉ = Rn at hside hsupp hsum
  have hsum0 : 0 ≤ ∑ z ∈ Finset.Icc (fun _ : Fin d => -Rn) (fun _ => Rn), π z ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdetA : 0 < detA := lt_of_lt_of_le (Real.rpow_pos_of_pos h2K0 _) hdet
  rw [WalkEnv.averageVar]
  suffices h : ∃ B : ℝ, 0 ≤ B ∧
      (2 ^ j * T₀)⁻¹ * B ≤ (2 * K) ^ C * U ^ (-(κ / 16)) * 2 ^ (-(s' * j)) / 8 ∧
      evariance (W.massAverage p t π) W.law ≤ ENNReal.ofReal B * W.slopeEnergy p t by
    obtain ⟨B, hB0, hB, h⟩ := h
    refine (mul_le_mul_right h _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht'0.le)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hB) _
  by_cases hcase : t ≤ (2 * K * U) ^ P
  · have hsideT : ∀ _k : Fin d,
        ((Rn : ℤ) : ℝ) - ((-Rn : ℤ) : ℝ) + 1 ≤ (2 * K * U) ^ P := by
      intro k
      refine (hside k).trans ?_
      have h1 : √(2 ^ j * T₀) ≤ 2 * √((2 * K * U) ^ P) :=
        hsq.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcase) zero_le_two)
      have hKU : 0 < 2 * K * U := mul_pos h2K0 hU0
      have h2' : √((2 * K * U) ^ P) = (2 * K * U) ^ (P / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hKU.le]
        ring_nf
      have h3' : 2 * (2 * K) ^ (κg + 3) ≤ (2 * K * U) ^ (P / 2) := by
        have h4' : 2 * (2 * K) ^ (κg + 3) ≤ (2 * K) ^ (κg + 4) := by
          rw [show κg + 4 = (κg + 3) + 1 by ring, Real.rpow_add h2K0 (κg + 3),
            Real.rpow_one, mul_comm]
          exact mul_le_mul_of_nonneg_left h2K (Real.rpow_nonneg h2K0.le _)
        refine h4'.trans ((Real.rpow_le_rpow_of_exponent_le h2K1
          (show κg + 4 ≤ P / 2 by linarith)).trans ?_)
        exact Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) (by linarith)
      have h5' : (2 * K * U) ^ P = (2 * K * U) ^ (P / 2) * (2 * K * U) ^ (P / 2) := by
        rw [← Real.rpow_add hKU]
        ring_nf
      rw [h2'] at h1
      rw [h5']
      refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _)).trans ?_
      rw [show (2 * K) ^ (κg + 3) * (2 * (2 * K * U) ^ (P / 2)) =
        (2 * (2 * K) ^ (κg + 3)) * (2 * K * U) ^ (P / 2) by ring]
      exact mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg hKU.le _)
    have h := hTV t (hUR.trans hTt) hcase π _ _ hsideT hsupp
    have hTb0 : 0 ≤ (2 * K * U) ^ P := Real.rpow_nonneg (mul_nonneg h2K0.le hU0.le) _
    have hH0 : 0 ≤ R ^ d * detA * (t / (U * R ^ 2)) :=
      mul_nonneg (mul_nonneg (pow_nonneg hR0.le _) hdetA.le)
        (div_nonneg ht0.le (mul_nonneg hU0.le (sq_nonneg _)))
    have hA : 0 ≤ (2 * K) ^ cT * ((2 * K * U) ^ P) ^ δ' :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hTb0 _)
    refine ⟨_, mul_nonneg hA (mul_nonneg (mul_nonneg ht0.le hsum0) hH0), ?_,
      h.trans (le_of_eq ?_)⟩
    swap
    · rw [lossFactor, ← ENNReal.ofReal_mul hA]
    rw [hl] at hsum
    exact var_real_short hd h2K hU hR0 hκ hT0 hT' hPδ ha' hdetA hKv hsum0 hsum hCs ht0.le htt'
  · have hsideV : ∀ _k : Fin d,
        ((Rn : ℤ) : ℝ) - ((-Rn : ℤ) : ℝ) + 1 ≤ (2 * K) ^ (κg + 4) * t := by
      intro k
      refine (hside k).trans ?_
      have h1 : √t ≤ t := by
        rw [Real.sqrt_le_left ht0.le]
        exact le_self_pow₀ (hT1.trans hTt) two_ne_zero
      have h2' : √(2 ^ j * T₀) ≤ 2 * t :=
        hsq.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)
      refine (mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg h2K0.le _)).trans ?_
      rw [show κg + 4 = (κg + 3) + 1 by ring, Real.rpow_add h2K0 (κg + 3), Real.rpow_one,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2K ht0.le)
        (Real.rpow_nonneg h2K0.le _)
    have h := hMV t π _ _ hUt hsideV hsupp
    have hA : 0 ≤ (2 * K) ^ cv * t ^ δ :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
    refine ⟨_, mul_nonneg hA (mul_nonneg (mul_nonneg (Real.sqrt_nonneg U) (sq_nonneg t))
      hsum0), ?_, h.trans (le_of_eq ?_)⟩
    swap
    · rw [lossFactor, ← ENNReal.ofReal_mul hA]
    rw [hl] at hsum
    exact var_real_long hd h2K hU hR hκ hδ hT hT' hTb hP (lt_of_not_ge hcase) htt' hbδ ha hdet
      hKv hsum0 hsum hCl

end HDHC.EllDecay
