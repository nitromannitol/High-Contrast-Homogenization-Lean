module

public import HDHC.Proofs.Compact.StationaryOscillation.Moments
public import HDHC.Proofs.Compact.StationaryOscillation.Power

/-!
# The size of the box sum of the differences

Helper for `StationaryOscillation.Stmt`: the `L^3`-norm of the box sum of the differences of the
area means is a fixed power of `2K t`.
-/

@[expose] public section

open scoped ENNReal

namespace HDHC.CompactK10

variable {K t : ℝ}

theorem sq_rpow_half (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The square of the bound of one difference. -/
theorem diffBound_sq_le (hK : 1 ≤ K) (ht : 1 ≤ t) (s : WalkConst) {c_A U M : ℝ}
    (hc_A : 1 ≤ c_A) (hUt : U ≤ t) (N2 𝓔 : ℝ≥0∞) (hN2 : N2 ≤ pw K t M M * 𝓔) :
    diffBound s K U c_A N2 ^ 2 ≤
      pw K t (c_A + (2 + max (s.cH (c_A * 6)) 0) * c_A + 2 + M) (1 + M) * 𝓔 := by
  have hc_A0 : 0 ≤ c_A := zero_le_one.trans hc_A
  set m : ℝ := max (s.cH (c_A * 6)) 0 with hm
  have h1 : ENNReal.ofReal (c_A * U) ≤ pw K t c_A 1 := by
    have h2 : pw K t c_A 1 = pw K t c_A 0 * pw K t 0 1 := by
      rw [pw_mul hK ht, add_zero, zero_add]
    rw [h2, ENNReal.ofReal_mul hc_A0, ← pw_time]
    exact mul_le_mul' (ofReal_le_pw hK hc_A0) (ENNReal.ofReal_le_ofReal hUt)
  have htwo : (2 : ℝ≥0∞) ≤ pw K t 2 0 := by
    have := ofReal_le_pw (t := t) hK (zero_le_two (α := ℝ))
    rwa [ENNReal.ofReal_ofNat] at this
  have h3 : (2 * ENNReal.ofReal ((2 * K) ^ m)) ^ c_A ≤ pw K t ((2 + m) * c_A) 0 := by
    have h4 : ENNReal.ofReal ((2 * K) ^ m) = pw K t m 0 := by
      unfold pw
      rw [Real.rpow_zero, mul_one]
    have h5 : 2 * ENNReal.ofReal ((2 * K) ^ m) ≤ pw K t (2 + m) 0 := by
      have h6 := pw_mul (t := t) hK ht 2 0 m 0
      rw [add_zero] at h6
      rw [h4, ← h6]
      exact mul_le_mul_left htwo _
    refine (ENNReal.rpow_le_rpow h5 hc_A0).trans_eq ?_
    rw [pw_rpow hK ht _ _ hc_A0, zero_mul]
  have h7 : 2 * N2 ≤ pw K t 2 0 * (pw K t M M * 𝓔) := mul_le_mul' htwo hN2
  have h8 : diffBound s K U c_A N2 ^ 2 =
      ENNReal.ofReal (c_A * U) * (2 * ENNReal.ofReal ((2 * K) ^ m)) ^ c_A * (2 * N2) := by
    unfold diffBound
    rw [← hm, mul_pow, mul_pow, sq_rpow_half, sq_rpow_half]
    congr 2
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  rw [h8]
  refine (mul_le_mul' (mul_le_mul' h1 h3) h7).trans_eq ?_
  have h9 : pw K t (c_A + (2 + m) * c_A + 2 + M) (1 + M) =
      pw K t c_A 1 * pw K t ((2 + m) * c_A) 0 * pw K t 2 0 * pw K t M M := by
    rw [pw_mul hK ht, pw_mul hK ht, pw_mul hK ht]
    congr 1; ring
  rw [h9]
  simp only [mul_assoc]

/-- The size of the bound of `3/2`-norm of `Z`, with exponents fixed before the environment. -/
theorem diff_size (d : ℕ) (s : WalkConst) (Cχ : ℝ) {c_A M CA : ℝ} (hc_A : 1 ≤ c_A)
    (hM : 0 ≤ M) (hCA : 0 ≤ CA) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ M ≤ b ∧ ∀ (K t U r ρ : ℝ) (J : ℕ) (𝓔 : ℝ≥0∞), 1 ≤ K →
      1 ≤ t → U ≤ t → 1 ≤ ρ → ρ ≤ (2 * K) ^ CA * √t * r → 0 ≤ r → r ≤ (2 * K * t) ^ M →
      (J : ℝ) ≤ 2 * √d * ρ + 3 →
      (ENNReal.ofReal ((1 + d * Cχ ^ 2) * ((d * (2 * J) : ℕ) : ℝ)) *
        ((((2 * J + 1) ^ d * d : ℕ) : ℝ≥0∞) * diffBound s K U c_A (pw K t M M * 𝓔))) ^ 2 ≤
        pw K t a b * 𝓔 := by
  set aB : ℝ := 4 * √d + 7 + CA + M with haB
  set bJ : ℝ := 1 / 2 + M with hbJ
  set cC : ℝ := 1 + d * Cχ ^ 2 with hcC
  set a1 : ℝ := cC + d + 2 + aB + (aB * d + d) with ha1
  set b1 : ℝ := bJ + bJ * d with hb1
  set m : ℝ := max (s.cH (c_A * 6)) 0 with hm
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : 0 ≤ m := le_max_right _ _
  have hc_A0 : 0 ≤ c_A := zero_le_one.trans hc_A
  have haB0 : 0 ≤ aB := by linarith only [haB, hsd, hCA, hM]
  have hbJ0 : 0 ≤ bJ := by linarith only [hbJ, hM]
  have hcC0 : 0 ≤ cC := add_nonneg zero_le_one (mul_nonneg hd0 (sq_nonneg _))
  have ha10 : 0 ≤ a1 := by
    have := mul_nonneg haB0 hd0
    linarith only [ha1, this, hcC0, hd0, haB0]
  have hb10 : 0 ≤ b1 := by
    have := mul_nonneg hbJ0 hd0
    linarith only [hb1, this, hbJ0]
  refine ⟨2 * a1 + (c_A + (2 + m) * c_A + 2 + M), 2 * b1 + (1 + M), ?_, ?_, ?_, ?_⟩
  · have := mul_nonneg (add_nonneg zero_le_two hm0) hc_A0
    linarith only [this, ha10, hc_A0, hM]
  · linarith only [hb10, hM]
  · linarith only [hb10]
  intro K t U r ρ J 𝓔 hK ht hUt hρ1 hρ hr0 hr hJ
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hJB : (2 : ℝ) * J + 1 ≤ (4 * √d + 7) * ρ := by
    have h1 := mul_nonneg hsd (sub_nonneg.2 hρ1)
    nlinarith only [hJ, hρ1, h1, hsd]
  have hρp : ENNReal.ofReal ρ ≤ pw K t (CA + M) bJ := by
    refine ENNReal.ofReal_le_ofReal (hρ.trans ?_)
    have h1 : r ≤ (2 * K) ^ M * t ^ M := by
      rwa [← Real.mul_rpow h2K.le ht0.le]
    have h2 : (2 * K) ^ (CA + M) * t ^ bJ =
        (2 * K) ^ CA * √t * ((2 * K) ^ M * t ^ M) := by
      rw [hbJ, Real.rpow_add h2K, Real.rpow_add ht0, Real.sqrt_eq_rpow]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.sqrt_nonneg _))
  have h2J : ENNReal.ofReal (2 * J + 1) ≤ pw K t aB bJ := by
    refine (ENNReal.ofReal_le_ofReal hJB).trans ?_
    have hc : (0 : ℝ) ≤ 4 * √d + 7 := by linarith only [hsd]
    have h1 : pw K t aB bJ = pw K t (4 * √d + 7) 0 * pw K t (CA + M) bJ := by
      rw [pw_mul hK ht, haB, zero_add, add_assoc]
    rw [h1, ENNReal.ofReal_mul hc]
    exact mul_le_mul' (ofReal_le_pw hK hc) hρp
  have htwo : ENNReal.ofReal 2 ≤ pw K t 2 0 := ofReal_le_pw hK zero_le_two
  have hdp : ENNReal.ofReal (d : ℝ) ≤ pw K t d 0 := ofReal_le_pw hK hd0
  have hcZ : ENNReal.ofReal (cC * ((d * (2 * J) : ℕ) : ℝ)) ≤
      pw K t cC 0 * (pw K t d 0 * (pw K t 2 0 * pw K t aB bJ)) := by
    have h1 : ((d * (2 * J) : ℕ) : ℝ) = d * (2 * J) := by push_cast; ring
    rw [h1, ENNReal.ofReal_mul hcC0, ENNReal.ofReal_mul hd0, ENNReal.ofReal_mul zero_le_two]
    refine mul_le_mul' (ofReal_le_pw hK hcC0) (mul_le_mul' hdp (mul_le_mul' htwo
      (le_trans (ENNReal.ofReal_le_ofReal ?_) h2J)))
    have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    linarith only [this]
  have hbox : (((2 * J + 1) ^ d * d : ℕ) : ℝ≥0∞) ≤ pw K t (aB * d) (bJ * d) * pw K t d 0 := by
    rw [Nat.cast_mul, Nat.cast_pow]
    refine mul_le_mul' ?_ ?_
    · have h1 : ((2 * J + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * J + 1) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [h1, ← pw_pow hK ht]
      exact pow_le_pow_left' h2J d
    · rwa [← ENNReal.ofReal_natCast]
  have hprod : ENNReal.ofReal (cC * ((d * (2 * J) : ℕ) : ℝ)) *
      (((2 * J + 1) ^ d * d : ℕ) : ℝ≥0∞) ≤ pw K t a1 b1 := by
    refine (mul_le_mul' hcZ hbox).trans_eq ?_
    rw [pw_mul hK ht, pw_mul hK ht, pw_mul hK ht, pw_mul hK ht, pw_mul hK ht]
    congr 1
    · rw [ha1]
      ring
    · rw [hb1]
      ring
  have hD := diffBound_sq_le hK ht s hc_A hUt (M := M) _ 𝓔 le_rfl
  rw [← mul_assoc, mul_pow]
  refine (mul_le_mul' (pow_le_pow_left' hprod 2) hD).trans_eq ?_
  rw [pw_pow hK ht, ← mul_assoc, pw_mul hK ht]
  congr 2 <;> push_cast <;> ring

end HDHC.CompactK10
