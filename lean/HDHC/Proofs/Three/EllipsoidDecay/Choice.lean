module

public import HDHC.Proofs.Walk.IterationLimit.Constant
public import HDHC.Defs.Walk.Iteration
public import HDHC.Defs.Compact.Decay

/-!
# The choices of the first time

Helpers for `EllipsoidDecay.Stmt`: the exponents of the iteration, the threshold for `U`, the upper
bound of `T_*`, and the step from the limit of the iteration to DEC.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.EllDecay

/-- The exponents `σ_i`, with `e_i = (2 + σ_i)/(d+2)` and a margin `τ`. -/
theorem exists_exponents (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha0 : 0 < a)
    (ha1 : a < min 1 (((d : ℝ) - 2) / 2)) :
    ∃ (τ : ℝ) (N : ℕ) (σ : ℕ → ℝ), 0 < τ ∧ 0 < N ∧ IsBootExponents N σ ∧ a < σ N ∧
      (∀ i, 0 ≤ σ i) ∧ (∀ i ≤ N, σ i ≤ 1) ∧
      ∀ i < N, 2 * ((2 + σ i) / (d + 2)) ≤ 1 ∧
        τ + 2 * ((2 + σ i) / (d + 2)) - 1 - σ i ≤ -σ (i + 1) ∧
        τ + 1 - (2 + σ i) / (d + 2) * d ≤ -σ (i + 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨sN, haN, hN1, hN2⟩ : ∃ sN : ℝ, a < sN ∧ sN < 1 ∧ 2 * sN < d - 2 := by
    have h1 := min_le_left (1 : ℝ) (((d : ℝ) - 2) / 2)
    have h2 := min_le_right (1 : ℝ) (((d : ℝ) - 2) / 2)
    exact ⟨(a + min 1 (((d : ℝ) - 2) / 2)) / 2, by linarith, by linarith, by linarith⟩
  have hsN0 : 0 < sN := ha0.trans haN
  obtain ⟨τ, hτ, hτ0⟩ : ∃ τ : ℝ, τ * (d + 2) = (d - 2 - 2 * sN) / 2 ∧ 0 < τ := by
    refine ⟨(d - 2 - 2 * sN) / (2 * (d + 2)), ?_, div_pos (by linarith) (by positivity)⟩
    field_simp
  obtain ⟨N, hN0, hstep⟩ : ∃ N : ℕ, 0 < N ∧ sN / N ≤ τ := by
    refine ⟨⌈sN / τ⌉₊, Nat.ceil_pos.2 (div_pos hsN0 hτ0), ?_⟩
    have hNr : (0 : ℝ) < ⌈sN / τ⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (div_pos hsN0 hτ0)
    rw [div_le_iff₀ hNr, mul_comm, ← div_le_iff₀ hτ0]
    exact Nat.le_ceil _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hsN' : sN / N * N = sN := div_mul_cancel₀ _ hNr.ne'
  have hq0 : 0 ≤ sN / N := div_nonneg hsN0.le hNr.le
  have hq : 0 < sN / N := div_pos hsN0 hNr
  generalize hqq : sN / N = q at hstep hsN' hq0 hq
  have hσN : (N : ℝ) * q = sN := by rw [mul_comm]; exact hsN'
  have hσle : ∀ i ≤ N, (i : ℝ) * q ≤ sN := fun i hi => by
    rw [← hσN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hq0
  have hsucc : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) * q = i * q + q := fun i => by
    push_cast
    ring
  refine ⟨τ, N, fun i => i * q, hτ0, hN0, ⟨hN0, by simp, fun i _ => ?_, ?_⟩, ?_,
    fun i => mul_nonneg (Nat.cast_nonneg _) hq0, fun i hi => (hσle i hi).trans hN1.le,
    fun i hi => ?_⟩
  · rw [hsucc]
    linarith
  · rw [hσN]
    exact hN1
  · dsimp only
    rw [hσN]
    exact haN
  · dsimp only
    have hσi := hσle i hi.le
    have hσ0 : 0 ≤ (i : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
    rw [hsucc]
    generalize (i : ℝ) * q = x at hσi hσ0 ⊢
    have h1 : 2 * ((2 + x) / (d + 2)) - 1 - x = -((d - 2 + x * d) / (d + 2)) := by
      field_simp
      ring
    have h1' : 1 - (2 + x) / (d + 2) * d = 2 * ((2 + x) / (d + 2)) - 1 - x := by
      field_simp
      ring
    have h2 : x + q + τ ≤ (d - 2 + x * d) / (d + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ d + 2)
      linear_combination 2 * hσi + h5 + 2 * hτ
    have h3 : (2 + x) / (d + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-- (SMALL) for `η = (2K)^C U^{-κ/16}` if `U` is large. -/
theorem exists_boot_threshold (N : ℕ) (σ : ℕ → ℝ) (hN0 : 0 < N) (hσN : 0 < σ N) (hσ1 : σ N < 1)
    (C κ : ℝ) (hκ0 : 0 < κ) :
    ∃ C₁ : ℝ, ∀ K U : ℝ, 1 < K → (2 * K) ^ C₁ ≤ U →
      IsBootSmall N σ fun _ => (2 * K) ^ C * U ^ (-(κ / 16)) := by
  have hβ0f : ∀ i, 0 ≤ bootFactor σ i := fun i => by
    unfold bootFactor
    exact Even.zpow_nonneg (by decide) _
  have hKmax0 : 0 ≤ ∑ i ∈ Finset.range N, bootFactor σ i := Finset.sum_nonneg fun i _ => hβ0f i
  have hle : ∀ i < N, bootFactor σ i ≤ ∑ i ∈ Finset.range N, bootFactor σ i := fun i hi =>
    Finset.single_le_sum (fun i _ => hβ0f i) (Finset.mem_range.2 hi)
  generalize ∑ i ∈ Finset.range N, bootFactor σ i = Kmax at hKmax0 hle
  have hq : (0 : ℝ) < 2 ^ (-(σ N) / 2) ∧ (2 : ℝ) ^ (-(σ N) / 2) < 1 :=
    ⟨Real.rpow_pos_of_pos two_pos _,
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩
  have hϑ0 : 0 < bootTarget (σ N) := by
    rw [bootTarget]
    exact div_pos (pow_pos (by linarith [hq.2]) 2) (by norm_num)
  have hϑ1 : bootTarget (σ N) ≤ 1 := by
    rw [bootTarget, div_le_one (by norm_num)]
    have := pow_le_one₀ (n := 2) (by linarith [hq.2] : (0 : ℝ) ≤ 1 - 2 ^ (-(σ N) / 2))
      (by linarith [hq.1])
    linarith
  generalize hϑ : bootTarget (σ N) = ϑ at hϑ0 hϑ1
  refine ⟨16 * (C + Kmax / ϑ) / κ, fun K U hK hU => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h1 : (2 * K) ^ C * U ^ (-(κ / 16)) ≤ 2 ^ (-(Kmax / ϑ)) := by
    have h3 : U ^ (-(κ / 16)) ≤ (2 * K) ^ (-(C + Kmax / ϑ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2K0 _) hU
        (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul h2K0.le]
      congr 1
      field_simp
    have h6 : (2 * K) ^ C * U ^ (-(κ / 16)) ≤ (2 * K) ^ (-(Kmax / ϑ)) := by
      refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
      rw [← Real.rpow_add h2K0]
      congr 1
      ring
    exact h6.trans (Real.rpow_le_rpow_of_nonpos two_pos h2K
      (neg_nonpos.2 (div_nonneg hKmax0 hϑ0.le)))
  have hU0 : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos h2K0 _) hU
  have hη0 : 0 ≤ (2 * K) ^ C * U ^ (-(κ / 16)) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
  generalize (2 * K) ^ C * U ^ (-(κ / 16)) = η₀ at h1 hη0 ⊢
  have hsmall : Kmax * η₀ ≤ ϑ := by
    have h3 : Kmax / ϑ ≤ 2 ^ (Kmax / ϑ) := W9.self_le_two_rpow _
    have h4 : Kmax ≤ ϑ * 2 ^ (Kmax / ϑ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hϑ0).1 h3
    refine (mul_le_mul_of_nonneg_left h1 hKmax0).trans ?_
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    exact h4
  have hκη : ∀ i < N, bootFactor σ i * η₀ ≤ ϑ := fun i hi =>
    le_trans (mul_le_mul_of_nonneg_right (hle i hi) hη0) hsmall
  have hbc : ∀ i ≤ N, bootConst σ (fun _ => η₀) i = 1 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [bootConst, ih (by omega), mul_one]
      exact max_eq_left ((hκη i (by omega)).trans hϑ1)
  rw [IsBootSmall, hbc (N - 1) (Nat.sub_le _ _), mul_one, hϑ]
  exact hκη (N - 1) (Nat.sub_lt hN0 one_pos)

/-- `T_* ≤ (2KU)^b` with `b = 2(E+κ_g) + 2(β+e) + κ + 2`. -/
theorem time_le {K U R T₀ E κg β e κ b : ℝ} (hb : b = 2 * (E + κg) + 2 * (β + e) + κ + 2)
    (hK : 1 < K) (hU : 1 ≤ U) (hR0 : 0 ≤ R) (hR : R ≤ (2 * K) ^ (E + κg) * U ^ (β + e))
    (hT : T₀ ≤ 2 * (U * R ^ 2 * U ^ κ)) (hEκ : 0 ≤ E + κg) (hβe : 0 ≤ β + e) (hκ : 0 ≤ κ) :
    T₀ ≤ (2 * K) ^ b * U ^ b := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : R ^ 2 ≤ (2 * K) ^ (2 * (E + κg)) * U ^ (2 * (β + e)) := by
    refine (pow_le_pow_left₀ hR0 hR 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_mul_natCast hU0.le,
      mul_comm (E + κg), mul_comm (β + e)]
    norm_num
  have h2 : (2 : ℝ) ≤ (2 * K) ^ (b - 2 * (E + κg)) := by
    refine h2K.trans ?_
    conv_lhs => rw [← Real.rpow_one (2 * K)]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h3 : U * U ^ (2 * (β + e)) * U ^ κ ≤ U ^ b := by
    nth_rewrite 1 [← Real.rpow_one U]
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hUκ : 0 ≤ U ^ κ := Real.rpow_nonneg hU0.le _
  have hBg : 0 ≤ (2 * K) ^ (2 * (E + κg)) := Real.rpow_nonneg h2K0.le _
  have hUβ : 0 ≤ U ^ (2 * (β + e)) := Real.rpow_nonneg hU0.le _
  have hBb : 0 ≤ (2 * K) ^ (b - 2 * (E + κg)) := Real.rpow_nonneg h2K0.le _
  refine hT.trans ?_
  calc 2 * (U * R ^ 2 * U ^ κ)
      ≤ (2 * K) ^ (b - 2 * (E + κg)) *
          (U * ((2 * K) ^ (2 * (E + κg)) * U ^ (2 * (β + e))) * U ^ κ) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hU0.le) hUκ)
          (mul_nonneg (mul_nonneg hU0.le (sq_nonneg _)) hUκ) hBb
    _ = ((2 * K) ^ (b - 2 * (E + κg)) * (2 * K) ^ (2 * (E + κg))) *
          (U * U ^ (2 * (β + e)) * U ^ κ) := by ring
    _ ≤ (2 * K) ^ b * U ^ b := by
        rw [← Real.rpow_add h2K0, sub_add_cancel]
        exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2K0.le _)

/-- The interface DEC from the limit of the iteration. -/
theorem decayVoltage_of_limit {d n : ℕ} {S : Type*} [MeasurableSpace S] (W : WalkEnv d n S)
    {K U sN T₀ cit c₄ δ₁ a C₀ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ} {p : Vec d}
    {u : Sample d S → Contact d n → ℝ}
    (hu : IsIterationLimit W K U sN T₀ p cit cw δ₁ c₄ u) (hK : 1 < K) (hU : 1 ≤ U)
    (h2 : 2 ≤ C₀) (hcit : cit ≤ C₀) (hc4 : c₄ ≤ C₀) (haN : a < sN) :
    IsDecayVoltage W K U T₀ a C₀ δ₁ cw p u := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h3 : (3 : ℝ) ≤ (2 * K) ^ C₀ := by
    calc (3 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K1 h2
  have hcc : (2 * K) ^ cit ≤ (2 * K) ^ C₀ := Real.rpow_le_rpow_of_exponent_le h2K1 hcit
  have h4 : (2 * K * U) ^ c₄ ≤ (2 * K * U) ^ C₀ :=
    Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le h2K1 hU) hc4
  refine ⟨hu.isSolution, hu.energy_lt_top, fun j => (hu.energy_le j).trans ?_,
    fun j => (hu.decay j).trans ?_, hu.slope_le.trans ?_,
    fun a'' r δ k h1 h2 => hu.weighted a'' r δ k h1 (h2.trans haN),
    fun h0 => (hu.higher h0).trans (ENNReal.ofReal_le_ofReal h4)⟩
  · exact mul_le_mul_left (le_of_eq_of_le (ENNReal.ofReal_ofNat 3).symm
      (ENNReal.ofReal_le_ofReal h3)) _
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 : (2 : ℝ) ^ (-(sN * j)) ≤ 2 ^ (-(a * j)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_mul_of_nonneg_right haN.le (Nat.cast_nonneg j)))
    refine h5.trans (le_mul_of_one_le_left (Real.rpow_nonneg zero_le_two _) ?_)
    linarith
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcc (by linarith))) _

end HDHC.EllDecay
