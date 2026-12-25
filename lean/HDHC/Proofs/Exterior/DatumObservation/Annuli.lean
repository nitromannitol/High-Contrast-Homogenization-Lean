module

public import HDHC.Proofs.Exterior.DatumObservation.Sample

/-!
# A weighted sum far from the data, by dyadic annuli

A nonnegative function on the cells whose sum over the cells at distance `r` from the data decays
like `r^{-20}` has a finite sum against the weight `(1 + |z - x₀|)^10`.
-/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC.ExtG

/-- Outside the ball of radius `R₀` around `x₀` the sum of `(1 + |z - x₀|)^10 g(z)` is small if the
sum of `g` over the cells at distance `r` from the data is at most `c t (t / r)^20 E`. -/
theorem tsum_rhoAt_mul_far_le {x₀ : Vec 4} {B : Set (Fin 4 → ℤ)} {R₀ cA t : ℝ} (hR : 1 ≤ R₀)
    (hcA : 0 ≤ cA) (ht : 0 ≤ t) (hB : ∀ z ∈ B, ‖intVec z - x₀‖ ≤ R₀ / 2)
    (g : (Fin 4 → ℤ) → ℝ≥0∞) (E : ℝ≥0∞)
    (h : ∀ r : ℝ, R₀ / 2 ≤ r →
      ∑' z : farCells B r, g z ≤ ENNReal.ofReal (cA * t * (t / r) ^ 20) * E)
    [DecidablePred fun z => ‖intVec z - x₀‖ ≤ R₀] :
    ∑' z, ENNReal.ofReal (rhoAt x₀ z ^ 10) *
        (if ‖intVec z - x₀‖ ≤ R₀ then 0 else g z) ≤
      ENNReal.ofReal (2 * cA * 4 ^ 10 * t * (2 * t) ^ 20 * (R₀ ^ 10)⁻¹) * E := by
  classical
  have hR0 : 0 < R₀ := zero_lt_one.trans_le hR
  set r : ℕ → ℝ := fun j => 2 ^ j * R₀ / 2 with hr
  have hr0 : ∀ j, 0 < r j := fun j => by simp only [hr]; positivity
  have hrR : ∀ j, R₀ / 2 ≤ r j := fun j => by
    have : R₀ ≤ 2 ^ j * R₀ := le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num))
    simp only [hr]
    linarith
  set F : ℕ → (Fin 4 → ℤ) → ℝ≥0∞ := fun j z =>
    ENNReal.ofReal ((8 * r j) ^ 10) * (farCells B (r j)).indicator g z with hF
  have h1 : ∀ z, ENNReal.ofReal (rhoAt x₀ z ^ 10) *
      (if ‖intVec z - x₀‖ ≤ R₀ then 0 else g z) ≤ ∑' j, F j z := by
    intro z
    split_ifs with hz
    · simp
    have hz' : R₀ < ‖intVec z - x₀‖ := not_le.1 hz
    have hex : ∃ j : ℕ, ‖intVec z - x₀‖ ≤ 2 ^ (j + 1) * R₀ := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (‖intVec z - x₀‖ / R₀) (one_lt_two (α := ℝ))
      rw [div_lt_iff₀ hR0] at hj
      refine ⟨j, hj.le.trans (mul_le_mul_of_nonneg_right ?_ hR0.le)⟩
      exact pow_le_pow_right₀ (by norm_num) j.le_succ
    set j := Nat.find hex with hj
    have hup : ‖intVec z - x₀‖ ≤ 2 ^ (j + 1) * R₀ := Nat.find_spec hex
    have hlow : 2 ^ j * R₀ ≤ ‖intVec z - x₀‖ := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, pow_zero, one_mul]
        exact hz'.le
      · have h2 := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h0] at h2
        exact (not_le.1 h2).le
    have hmem : z ∈ farCells B (r j) := by
      intro z' hz''
      have h2 : ‖intVec (z - z')‖ ≤ latticeSize (z - z') := by
        refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
        have h3 : ((z - z') i).natAbs ≤ latticeSize (z - z') :=
          Finset.le_sup (f := fun i => ((z - z') i).natAbs) (Finset.mem_univ i)
        rw [intVec, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast h3
      have h3 : intVec (z - z') = (intVec z - x₀) - (intVec z' - x₀) := by
        funext i
        simp [intVec]
      have h4 := norm_sub_norm_le (intVec z - x₀) (intVec z' - x₀)
      rw [← h3] at h4
      have h5 := hB z' hz''
      have h6 : R₀ ≤ 2 ^ j * R₀ := le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num))
      simp only [hr]
      linarith
    refine le_trans ?_ (ENNReal.le_tsum j)
    simp only [hF, Set.indicator_of_mem hmem]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h2 : rhoAt x₀ z ≤ 8 * r j := by
      have h3 : 1 ≤ 2 ^ j * R₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
      rw [pow_succ] at hup
      simp only [rhoAt, hr]
      linarith
    exact pow_le_pow_left₀ (zero_le_one.trans (one_le_rhoAt _ _)) h2 10
  set a : ℝ := cA * 4 ^ 10 * t * (2 * t) ^ 20 * (R₀ ^ 10)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  have h2 : ∀ j, ∑' z, F j z ≤ ENNReal.ofReal (a * (1 / 2) ^ j) * E := by
    intro j
    simp only [hF]
    rw [ENNReal.tsum_mul_left, ← tsum_subtype (farCells B (r j)) g]
    refine (mul_le_mul_right (h _ (hrR j)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) (hr0 j).le) _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h3 : (8 * r j) ^ 10 * (cA * t * (t / r j) ^ 20) = a * ((1 / 2) ^ j) ^ 10 := by
      have h4 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
      have h5 := hR0.ne'
      have h6 : 8 * r j = 4 * (2 ^ j * R₀) := by simp only [hr]; ring
      have h7 : t / r j = 2 * t * (2 ^ j * R₀)⁻¹ := by
        simp only [hr]
        rw [div_div_eq_mul_div, div_eq_mul_inv, mul_comm t 2]
      rw [h6, h7, ha, one_div, inv_pow]
      generalize (2 : ℝ) ^ j = P at h4 ⊢
      generalize 2 * t = s
      field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ ha0
    exact pow_le_of_le_one (pow_nonneg (by norm_num) _)
      (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_comm]
  refine (ENNReal.tsum_le_tsum h2).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ha0 (pow_nonneg (by norm_num) _))
    (summable_geometric_two.mul_left a), tsum_mul_left, tsum_geometric_two]
  congr 1
  rw [ha]
  ring

end HDHC.ExtG
