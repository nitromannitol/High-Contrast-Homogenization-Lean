import HDHCPlane.Proofs.Iteration.Exponents
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scales of `l:cmp` and the final sum

Helpers for `l:cmp` (S27): for `R ≥ C₂ Λ^{m₂}` the radii `r = R^{1-κ/2}` and `ϱ = R^{1-ς}` satisfy
all that the proof uses.
-/

namespace HDHC.Plane.P10

/-- What `l:cmp` needs from `R ≥ C₂ Λ^{m₂}`, with `δ = R^{-α-κ/160}`. -/
structure CmpScales (C₁ CL Λ κ α R r ϱ δ : ℝ) (m₁ mL N : ℕ) : Prop where
  two_le : 2 ≤ r
  r_le : r ≤ ϱ
  large : C₁ * Λ ^ m₁ * r ≤ ϱ
  tail : CL * Λ ^ mL * (r / ϱ) ^ N ≤ 1 / (64 * Λ)
  main : (r / ϱ) ^ (99 / 100 : ℝ) * ϱ ^ (-α) ≤ δ
  pow : (r / ϱ) ^ N ≤ δ
  four : r ^ (-α - κ / 2) ≤ δ
  four' : ϱ ^ (-α - κ / 2) ≤ δ
  inv : r⁻¹ ≤ δ

theorem cmpScales {C₁ CL Λ κ α R : ℝ} {m₁ mL : ℕ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hα : κ ≤ α) (hα' : α ≤ 3 / 5) (hΛ : 1 ≤ Λ) (hC₁ : 1 ≤ C₁) (hCL : 1 ≤ CL)
    (hR : (4 + C₁ ^ (16 / (3 * κ)) + (64 * CL) ^ 2) *
      Λ ^ (⌈16 * (m₁ : ℝ) / (3 * κ)⌉₊ + 2 * (mL + 1)) ≤ R) :
    CmpScales C₁ CL Λ κ α R (R ^ (1 - κ / 2)) (R ^ (1 - expShort κ α)) (R ^ (-α - κ / 160))
      m₁ mL ⌈2 / (κ / 2)⌉₊ := by
  obtain ⟨hς0, hςν, h38, e1, e2, -, e4, -⟩ := Exponents.proof κ α hκ hκ' hα hα'
  set ς := expShort κ α with hς
  set N := ⌈2 / (κ / 2)⌉₊ with hN
  set m₂ := ⌈16 * (m₁ : ℝ) / (3 * κ)⌉₊ + 2 * (mL + 1) with hm₂
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  have hCL0 : 0 < CL := one_pos.trans_le hCL
  have hα0 : 0 < α := hκ.trans_le hα
  have hΛm : 1 ≤ Λ ^ m₂ := one_le_pow₀ hΛ
  have hA : 0 ≤ C₁ ^ (16 / (3 * κ)) := Real.rpow_nonneg hC₁0.le _
  have hB : 0 ≤ (64 * CL) ^ 2 := sq_nonneg _
  have hR4 : 4 ≤ R := by
    refine le_trans ?_ hR
    refine le_trans ?_ (le_mul_of_one_le_right (by linarith) hΛm)
    linarith
  have hR1 : 1 ≤ R := le_trans (by norm_num) hR4
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hquot : R ^ (1 - κ / 2) / R ^ (1 - ς) = R ^ (-(κ / 2 - ς)) := by
    rw [← Real.rpow_sub hR0]
    congr 1
    ring
  have hr2 : 2 ≤ R ^ (1 - κ / 2) := by
    have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    calc (2 : ℝ) = 4 ^ (1 / 2 : ℝ) := h1.symm
      _ ≤ R ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hR4 (by norm_num)
      _ ≤ R ^ (1 - κ / 2) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hr1 : 1 ≤ R ^ (1 - κ / 2) := le_trans one_le_two hr2
  have hr0 : 0 < R ^ (1 - κ / 2) := one_pos.trans_le hr1
  have hrϱ : R ^ (1 - κ / 2) ≤ R ^ (1 - ς) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hNκ : 2 / (κ / 2) ≤ (N : ℝ) := Nat.le_ceil _
  have hNhalf : 1 / 2 ≤ (N : ℝ) * (κ / 2 - ς) := by
    have h1 : 2 / (κ / 2) * (3 / 8 * (κ / 2)) ≤ (N : ℝ) * (κ / 2 - ς) :=
      mul_le_mul hNκ h38 (by positivity) (Nat.cast_nonneg _)
    have h2 : 2 / (κ / 2) * (3 / 8 * (κ / 2)) = 3 / 4 := by
      field_simp
      ring
    linarith
  have hpowN : (R ^ (1 - κ / 2) / R ^ (1 - ς)) ^ N = R ^ (-((N : ℝ) * (κ / 2 - ς))) := by
    rw [hquot, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    congr 1
    ring
  have hfour : (R ^ (1 - κ / 2)) ^ (-α - κ / 2) ≤ R ^ (-α - κ / 160) := by
    rw [← Real.rpow_mul hR0.le]
    refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
    have : (1 - κ / 2) * (-α - κ / 2) = -((1 - κ / 2) * (α + κ / 2)) := by ring
    linarith
  refine ⟨hr2, hrϱ, ?_, ?_, ?_, ?_, hfour, ?_, ?_⟩
  · have hb : 0 < C₁ * Λ ^ m₁ := by positivity
    have h1 : (C₁ * Λ ^ m₁) ^ (16 / (3 * κ)) ≤ R := by
      rw [Real.mul_rpow hC₁0.le (by positivity), ← Real.rpow_natCast Λ m₁,
        ← Real.rpow_mul hΛ0.le]
      refine le_trans ?_ hR
      refine mul_le_mul (by linarith) ?_ (Real.rpow_nonneg hΛ0.le _) (by positivity)
      rw [← Real.rpow_natCast Λ m₂]
      refine Real.rpow_le_rpow_of_exponent_le hΛ ?_
      have h2 : 16 * (m₁ : ℝ) / (3 * κ) ≤ (⌈16 * (m₁ : ℝ) / (3 * κ)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (m₁ : ℝ) * (16 / (3 * κ)) = 16 * (m₁ : ℝ) / (3 * κ) := by ring
      rw [h3, hm₂]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) mL]
    have h4 : C₁ * Λ ^ m₁ ≤ R ^ (κ / 2 - ς) := by
      have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hb.le _) h1
        (by positivity : 0 ≤ 3 * κ / 16)
      rw [← Real.rpow_mul hb.le, show 16 / (3 * κ) * (3 * κ / 16) = 1 by field_simp,
        Real.rpow_one] at h5
      exact h5.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
    refine (mul_le_mul_of_nonneg_right h4 hr0.le).trans (le_of_eq ?_)
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  · have h1 : (64 * CL * Λ ^ (mL + 1)) ^ 2 ≤ R := by
      rw [mul_pow, ← pow_mul]
      refine le_trans ?_ hR
      refine mul_le_mul (by linarith) (pow_le_pow_right₀ hΛ ?_) (by positivity) (by positivity)
      omega
    have h2 : 64 * CL * Λ ^ (mL + 1) ≤ R ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le h1
    have h3 : (R ^ (1 - κ / 2) / R ^ (1 - ς)) ^ N ≤ (R ^ (1 / 2 : ℝ))⁻¹ := by
      rw [hpowN, ← Real.rpow_neg hR0.le]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have h4 : (R ^ (1 - κ / 2) / R ^ (1 - ς)) ^ N ≤ (64 * CL * Λ ^ (mL + 1))⁻¹ :=
      h3.trans (inv_anti₀ (by positivity) h2)
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp
  · rw [hquot, ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
    have : -(κ / 2 - ς) * (99 / 100) + (1 - ς) * -α =
        -(99 / 100 * (κ / 2 - ς) + α * (1 - ς)) := by ring
    linarith
  · rw [hpowN]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  · exact (Real.rpow_le_rpow_of_nonpos hr0 hrϱ (by linarith)).trans hfour
  · rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)).trans hfour

/-- The sum of all terms is at most `C Λ^m M' δ`. -/
theorem cmp_total_le {Λ CL CO2 COn CB M2 M4 M' δ r ρ₁ ρ₂ u v w : ℝ} {mL mO mB cm : ℕ}
    (hΛ : 1 ≤ Λ) (hCL : 0 ≤ CL) (hCO2 : 0 ≤ CO2) (hCB : 0 ≤ CB)
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4) (hM' : 1 ≤ M') (hr : 0 < r)
    (hρ2 : 0 ≤ ρ₂) (hu1 : u ≤ 1) (h1 : ρ₁ * u ≤ δ) (h2 : ρ₂ ≤ δ)
    (hv : v ≤ δ) (hw : w ≤ δ) (hinv : r⁻¹ ≤ δ) :
    8 * Λ * (CL * Λ ^ mL) * (ρ₁ + ρ₂) * (12 * CO2 * Λ ^ (mO + 1) * M' * u) +
        8 * Λ * (CL * Λ ^ mL) * ρ₂ +
        3200 * Λ ^ 3 * (M' * (CB * Λ ^ mB) ^ 2 * v) +
        3200 * Λ ^ 3 * (M' * (CB * Λ ^ mB) ^ 2 * v) +
        3200 * Λ ^ 3 * (16 * (CL * Λ ^ mL) ^ 2) *
          (12 * CO2 * Λ ^ (mO + 1) * M' *
            (12 * COn * Λ ^ (mO + 1) * (CB * Λ ^ mB)) ^ 2 * w) +
        3 * Λ / r * (M2 * Λ ^ cm) + Λ / r * ((CB * Λ ^ mB) * (M4 * Λ ^ cm)) +
        Λ / r * ((CB * Λ ^ mB) * (M4 * Λ ^ cm)) ≤
      (1 + 16 * CL * (12 * CO2) + 8 * CL + 6400 * CB ^ 2 +
          51200 * CL ^ 2 * (12 * CO2 * (12 * COn * CB) ^ 2) + 3 * M2 + 2 * CB * M4) *
        Λ ^ (2 * mL + 3 * mO + 2 * mB + cm + 6) * M' * δ := by
  set m := 2 * mL + 3 * mO + 2 * mB + cm + 6 with hm
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM'
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have hδ : 0 ≤ δ := hr'.trans hinv
  have up : ∀ (K : ℝ) (k : ℕ), 0 ≤ K → k ≤ m → K * Λ ^ k * (M' * δ) ≤ K * Λ ^ m * (M' * δ) :=
    fun K k hK hk => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hk) hK) (mul_nonneg hM'0 hδ)
  have hδM : δ ≤ M' * δ := le_mul_of_one_le_left hδ hM'
  have h3 : ρ₂ * u ≤ δ := (mul_le_of_le_one_right hρ2 hu1).trans h2
  have t1 : 8 * Λ * (CL * Λ ^ mL) * (ρ₁ + ρ₂) * (12 * CO2 * Λ ^ (mO + 1) * M' * u) ≤
      16 * CL * (12 * CO2) * Λ ^ m * (M' * δ) := by
    have e : 8 * Λ * (CL * Λ ^ mL) * (ρ₁ + ρ₂) * (12 * CO2 * Λ ^ (mO + 1) * M' * u) =
        8 * CL * (12 * CO2) * Λ ^ (mL + mO + 2) * (M' * (ρ₁ * u + ρ₂ * u)) := by ring
    rw [e]
    refine le_trans ?_ (up _ (mL + mO + 2) (by positivity) (by omega))
    have : M' * (ρ₁ * u + ρ₂ * u) ≤ M' * (δ + δ) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h3) hM'0
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  have t2 : 8 * Λ * (CL * Λ ^ mL) * ρ₂ ≤ 8 * CL * Λ ^ m * (M' * δ) := by
    have e : 8 * Λ * (CL * Λ ^ mL) * ρ₂ = 8 * CL * Λ ^ (mL + 1) * ρ₂ := by ring
    rw [e]
    refine le_trans ?_ (up _ (mL + 1) (by positivity) (by omega))
    exact mul_le_mul_of_nonneg_left (h2.trans hδM) (by positivity)
  have t3 : 3200 * Λ ^ 3 * (M' * (CB * Λ ^ mB) ^ 2 * v) ≤
      3200 * CB ^ 2 * Λ ^ m * (M' * δ) := by
    have e : 3200 * Λ ^ 3 * (M' * (CB * Λ ^ mB) ^ 2 * v) =
        3200 * CB ^ 2 * Λ ^ (2 * mB + 3) * (M' * v) := by ring
    rw [e]
    refine le_trans ?_ (up _ (2 * mB + 3) (by positivity) (by omega))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hM'0) (by positivity)
  have t4 : 3200 * Λ ^ 3 * (16 * (CL * Λ ^ mL) ^ 2) *
      (12 * CO2 * Λ ^ (mO + 1) * M' *
        (12 * COn * Λ ^ (mO + 1) * (CB * Λ ^ mB)) ^ 2 * w) ≤
      51200 * CL ^ 2 * (12 * CO2 * (12 * COn * CB) ^ 2) * Λ ^ m * (M' * δ) := by
    have e : 3200 * Λ ^ 3 * (16 * (CL * Λ ^ mL) ^ 2) *
        (12 * CO2 * Λ ^ (mO + 1) * M' *
          (12 * COn * Λ ^ (mO + 1) * (CB * Λ ^ mB)) ^ 2 * w) =
        51200 * CL ^ 2 * (12 * CO2 * (12 * COn * CB) ^ 2) *
          Λ ^ (2 * mL + 3 * mO + 2 * mB + 6) * (M' * w) := by ring
    rw [e]
    refine le_trans ?_ (up _ (2 * mL + 3 * mO + 2 * mB + 6) (by positivity) (by omega))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hM'0) (by positivity)
  have t5 : 3 * Λ / r * (M2 * Λ ^ cm) ≤ 3 * M2 * Λ ^ m * (M' * δ) := by
    have e : 3 * Λ / r * (M2 * Λ ^ cm) = 3 * M2 * Λ ^ (cm + 1) * r⁻¹ := by ring
    rw [e]
    refine le_trans ?_ (up _ (cm + 1) (by positivity) (by omega))
    exact mul_le_mul_of_nonneg_left (hinv.trans hδM) (by positivity)
  have t6 : Λ / r * ((CB * Λ ^ mB) * (M4 * Λ ^ cm)) ≤ CB * M4 * Λ ^ m * (M' * δ) := by
    have e : Λ / r * ((CB * Λ ^ mB) * (M4 * Λ ^ cm)) =
        CB * M4 * Λ ^ (mB + cm + 1) * r⁻¹ := by ring
    rw [e]
    refine le_trans ?_ (up _ (mB + cm + 1) (by positivity) (by omega))
    exact mul_le_mul_of_nonneg_left (hinv.trans hδM) (by positivity)
  have t0 : 0 ≤ Λ ^ m * (M' * δ) := mul_nonneg (pow_nonneg hΛ0 _) (mul_nonneg hM'0 hδ)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add t1 t2) t3) t3) t4) t5) t6) t6).trans ?_
  refine (le_add_of_nonneg_right t0).trans (le_of_eq ?_)
  ring

end HDHC.Plane.P10
