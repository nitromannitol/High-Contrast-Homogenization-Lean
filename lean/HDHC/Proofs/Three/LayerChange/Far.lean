module

public import HDHC.Proofs.Three.LayerChange.Sum

/-!
# The far region for a unit test

Helper for node AC19c. Far from the data `AdjointFar` makes the local costs decay like any power of
the distance.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S}

/-- The decay in the distance `L ≥ T^K₁`, `K₁ ≥ 5`. -/
theorem far_decay {t T K1 : ℝ} {L : ℕ} (ht : 0 < t) (hT : 1 ≤ T) (htT : t ≤ T) (hK1 : 5 ≤ K1)
    (hL : T ^ K1 ≤ 1 + (L : ℝ)) (hL1 : 1 ≤ L) :
    t * (t / ((L : ℝ) / 2)) ^ (8 * d + 1) ≤
      4 ^ (8 * d + 1) * ((1 + (L : ℝ)) ^ (4 * d))⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have h14 : (0 : ℝ) < 1 + L := by linarith
  have h7 : t / ((L : ℝ) / 2) ≤ 4 * t / (1 + L) := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ hL0 h14]
    nlinarith only [hL1', ht]
  have h9 : (t / ((L : ℝ) / 2)) ^ (8 * d + 1) ≤ (4 * t / (1 + L)) ^ (8 * d + 1) :=
    pow_le_pow_left₀ (div_nonneg ht.le (by linarith)) h7 _
  have h10 : t ^ (8 * d + 2) ≤ (1 + (L : ℝ)) ^ (4 * d + 1) := by
    have h12 : t ^ (8 * d + 2) ≤ (T ^ K1) ^ (4 * d + 1) := by
      refine (pow_le_pow_left₀ ht.le htT _).trans ?_
      rw [← Real.rpow_natCast T, ← Real.rpow_natCast (T ^ K1), ← Real.rpow_mul hT0.le]
      refine Real.rpow_le_rpow_of_exponent_le hT ?_
      have h13 : (5 : ℝ) * (4 * d + 1) ≤ K1 * (4 * d + 1) :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)
      push_cast
      linarith
    exact h12.trans (pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) hL _)
  refine (mul_le_mul_of_nonneg_left h9 ht.le).trans ?_
  have e1 : t * (4 * t / (1 + L)) ^ (8 * d + 1) =
      4 ^ (8 * d + 1) * (t ^ (8 * d + 2) / (1 + L) ^ (8 * d + 1)) := by
    rw [div_pow, mul_pow, pow_succ t (8 * d + 1)]
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e2 : (1 + (L : ℝ)) ^ (8 * d + 1) =
      (1 + (L : ℝ)) ^ (4 * d) * (1 + (L : ℝ)) ^ (4 * d + 1) := by
    rw [← pow_add]
    congr 1
    ring
  have e3 : t ^ 2 * t ^ (8 * d) = t ^ (8 * d + 2) := by
    rw [← pow_add, add_comm]
  rw [e2, div_le_iff₀ (mul_pos (pow_pos h14 _) (pow_pos h14 _)),
    inv_mul_cancel_left₀ (pow_ne_zero _ h14.ne')]
  exact h10

/-- **The far region.** -/
theorem far_sum_le (hM : W8.IsMeasurableEnv W) (kE : ℕ) {aE : ℝ}
    {f : Sample d S → (Fin d → ℤ) → ℝ} (hfm : ∀ z, Measurable fun x => f x z)
    (z₀ : Fin d → ℤ) {D : ℕ} {t T K1 cA Qw Qz : ℝ} (ht : 0 < t) (hT : 1 ≤ T) (htT : t ≤ T)
    (hK1 : 5 ≤ K1) (hD : T ^ K1 ≤ D) (hcA : 0 ≤ cA) (hQw : 0 ≤ Qw) (hQz : 0 ≤ Qz)
    (hw : ∀ z, (∫⁻ x, ENNReal.ofReal (W8.wsum W kE x z) ^ (2 * aE) ∂W.law) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal Qw)
    (hZ : lqNorm 2 (fun x => ∑' w, ENNReal.ofReal (f x w)) W.law ≤ ENNReal.ofReal Qz)
    (hbox : ∀ z, D < latticeSize (z - z₀) → ∀ᵐ x ∂W.law,
      ENNReal.ofReal (∑ w ∈ latticeBox kE z, f x w) ≤
        ENNReal.ofReal (cA * t * (t / ((latticeSize (z - z₀) : ℝ) / 2)) ^ (8 * d + 1)) *
          ∑' w, ENNReal.ofReal (f x w)) :
    ∑' z, (if D < latticeSize (z - z₀) then
        (∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law) ^ (1 / 2 : ℝ) else 0) ≤
      ENNReal.ofReal (√(cA * 4 ^ (8 * d + 1) * (Qw * Qz)) * (W8.latticeSum d).toReal) := by
  obtain ⟨Qf, hQf⟩ : ∃ x : ℝ, x = cA * 4 ^ (8 * d + 1) * (Qw * Qz) := ⟨_, rfl⟩
  have hQf0 : 0 ≤ Qf := by
    rw [hQf]
    exact mul_nonneg (mul_nonneg hcA (by positivity)) (mul_nonneg hQw hQz)
  have h1 : ∀ z, D < latticeSize (z - z₀) → ∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law ≤
      ENNReal.ofReal (Qf * ((1 + (latticeSize (z - z₀) : ℝ)) ^ (4 * d))⁻¹) := by
    intro z hz
    have h2 := hbox z hz
    obtain ⟨L, hL⟩ : ∃ N : ℕ, N = latticeSize (z - z₀) := ⟨_, rfl⟩
    rw [← hL] at hz h2 ⊢
    have hDL : (D : ℝ) + 1 ≤ L := by exact_mod_cast hz
    have hF0 : 0 ≤ cA * t * (t / ((L : ℝ) / 2)) ^ (8 * d + 1) :=
      mul_nonneg (mul_nonneg hcA ht.le)
        (pow_nonneg (div_nonneg ht.le (div_nonneg (Nat.cast_nonneg _) two_pos.le)) _)
    have h3 := far_region_le (W := W) kE (a := aE) hfm hM z
      (F := ENNReal.ofReal (cA * t * (t / ((L : ℝ) / 2)) ^ (8 * d + 1))) ENNReal.ofReal_ne_top h2
    refine h3.trans ((mul_le_mul_right (mul_le_mul' (hw z) hZ) _).trans ?_)
    rw [← ENNReal.ofReal_mul hQw, ← ENNReal.ofReal_mul hF0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdecay := far_decay (d := d) (t := t) (T := T) (K1 := K1) (L := L) ht hT htT hK1
      (by
        have : (0 : ℝ) ≤ 1 := zero_le_one
        linarith) (by omega)
    rw [hQf, mul_assoc cA t]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hcA)
      (mul_nonneg hQw hQz)).trans (le_of_eq (by ring))
  have h2 : ∀ z, (if D < latticeSize (z - z₀) then
        (∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law) ^ (1 / 2 : ℝ) else 0) ≤
      ENNReal.ofReal (√Qf) *
        ENNReal.ofReal (((1 + (latticeSize (z - z₀) : ℝ)) ^ (2 * d))⁻¹) := by
    intro z
    split_ifs with hz
    swap
    · exact zero_le
    refine (rpow_half_le_sqrt (h1 z hz)).trans (le_of_eq ?_)
    have h3 : ((1 + (latticeSize (z - z₀) : ℝ)) ^ (4 * d))⁻¹ =
        (((1 + (latticeSize (z - z₀) : ℝ)) ^ (2 * d))⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      congr 2
      ring
    rw [h3, Real.sqrt_mul hQf0, Real.sqrt_sq (by positivity),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, ← hQf, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_toReal (W8.latticeSum_ne_top d)]
  refine mul_le_mul_right ?_ _
  refine le_trans (le_of_eq ?_) (W8.tsum_inv_latticeSize_le d)
  exact (Equiv.subRight z₀).tsum_eq
    fun z => ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹)

end HDHC.H5
