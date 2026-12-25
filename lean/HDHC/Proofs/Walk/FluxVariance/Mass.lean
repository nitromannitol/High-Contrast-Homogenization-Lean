module

public import HDHC.Proofs.Walk.FluxVariance.Records
public import HDHC.Proofs.Walk.FluxVariance.Basic

/-!
# Moments of the mass in boxes and with summable weights

Helpers for node (6.6). -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem le_two_mul_rpow_self {M K : ℝ} (hM : 0 ≤ M) (hK : 1 ≤ K) : M ≤ (2 * K) ^ M := by
  have h1 : M ≤ (2 : ℝ) ^ M := by
    rcases le_total M 1 with h | h
    · exact h.trans (Real.one_le_rpow one_le_two hM)
    · have h2 := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) h
      rw [one_add_one_eq_two, mul_one] at h2
      linarith
  exact h1.trans (Real.rpow_le_rpow (by norm_num) (by linarith) hM)

theorem lintegral_faceSum_mass_rpow (d : ℕ) (s : WalkConst) {q : ℝ} (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → E.IsEnvironment s K U → ∀ z : Fin d → ℤ,
      ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ^ q ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c) := by
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  obtain ⟨cm, hcm⟩ := lintegral_wsum_rpow d s.k s (q := c1 * q)
    (one_le_mul_of_one_le_of_one_le hc11 hq)
  refine ⟨max (c1 * q + cm) 0, le_max_right _ _, fun n S _ E K U hK hE z => ?_⟩
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum z (E.mass x)) ^ q ≤
      ENNReal.ofReal c1 ^ q * ENNReal.ofReal (wsum E s.k x z) ^ (c1 * q) := by
    filter_upwards [ae_goodSample hE] with x hx
    have hh : 1 ≤ wsum E s.k x z := one_le_wsum hx.field.one_le_H _ _
    have h2 : faceSum z (E.mass x) ≤ c1 * wsum E s.k x z ^ c1 :=
      hx.mass.mass_le z _ (weightBound_wsum hx.field.one_le_H _ _)
    have h3 : ENNReal.ofReal (faceSum z (E.mass x)) ≤
        ENNReal.ofReal c1 * ENNReal.ofReal (wsum E s.k x z) ^ c1 := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith),
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ q)]
    exact ENNReal.rpow_le_rpow h3 (by linarith)
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    ENNReal.ofReal_ne_top)]
  refine (mul_le_mul' le_rfl (hcm n S E K U hK hE z)).trans ?_
  have h4 : c1 ^ q ≤ (2 * K) ^ (c1 * q) := by
    rw [Real.rpow_mul hK0.le]
    exact Real.rpow_le_rpow (by linarith) (le_two_mul_rpow_self (by linarith) hK) (by linarith)
  rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hK0.le _)).trans ?_
  rw [← Real.rpow_add hK0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)

theorem measurable_ofReal_faceSum_mass (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) :
    Measurable fun x => ENNReal.ofReal (faceSum z (E.mass x)) :=
  (Finset.measurable_sum _ fun _ _ => (isMeasurableEnv hE).mass _).ennreal_ofReal

/-- The fourth moment of the mass of a box. -/
theorem lintegral_box_mass_four (d : ℕ) (s : WalkConst) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → E.IsEnvironment s K U → ∀ A : Finset (Fin d → ℤ),
      ∫⁻ x, (∑ z ∈ A, ENNReal.ofReal (faceSum z (E.mass x))) ^ 4 ∂E.law ≤
        ENNReal.ofReal (((A.card : ℝ) * (2 * K) ^ c) ^ 4) := by
  obtain ⟨c, hc0, hc⟩ := lintegral_faceSum_mass_rpow d s (q := 4) (by norm_num)
  refine ⟨c / 4, by positivity, fun n S _ E K U hK hE A => ?_⟩
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have h1 := lintegral_sum_rpow_le (μ := E.law) (q := 4) (by norm_num) A
    (fun z x => ENNReal.ofReal (faceSum z (E.mass x)))
    (measurable_ofReal_faceSum_mass hE)
  have h2 : ∀ z ∈ A, (∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ^ (4 : ℝ) ∂E.law) ^
      (1 / (4 : ℝ)) ≤ ENNReal.ofReal ((2 * K) ^ (c / 4)) := fun z _ => by
    refine (ENNReal.rpow_le_rpow (hc n S E K U hK hE z) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK0.le _) (by norm_num),
      ← Real.rpow_mul hK0.le]
    congr 2
    ring
  have h3 := ENNReal.rpow_le_rpow (h1.trans (Finset.sum_le_sum h2)) (by norm_num : (0 : ℝ) ≤ 4)
  rw [← ENNReal.rpow_mul, Finset.sum_const, nsmul_eq_mul] at h3
  norm_num only at h3
  rw [ENNReal.rpow_one] at h3
  simp only [ENNReal.rpow_ofNat] at h3
  refine h3.trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_pow (by positivity)]

/-- The second moment of a sum of the masses with summable weights. -/
theorem lintegral_weighted_mass_sq (d : ℕ) (s : WalkConst) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → E.IsEnvironment s K U → ∀ w : (Fin d → ℤ) → ℝ≥0∞,
      ∫⁻ x, (∑' z, w z * ENNReal.ofReal (faceSum z (E.mass x))) ^ 2 ∂E.law ≤
        (∑' z, w z) ^ 2 * ENNReal.ofReal ((2 * K) ^ c) := by
  obtain ⟨c, hc0, hc⟩ := lintegral_faceSum_mass_rpow d s (q := 2) (by norm_num)
  refine ⟨c, hc0, fun n S _ E K U hK hE w => ?_⟩
  have hm := measurable_ofReal_faceSum_mass (E := E) hE
  have h1 : ∀ x, (∑' z, w z * ENNReal.ofReal (faceSum z (E.mass x))) ^ 2 ≤
      (∑' z, w z) * ∑' z, w z * ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 := fun x => by
    have h := tsum_mul_sq_le w (fun z => ENNReal.ofReal (faceSum z (E.mass x))) fun _ => 1
    simp only [mul_one, one_pow] at h
    exact h.trans_eq (mul_comm _ _)
  refine (lintegral_mono h1).trans ?_
  have h3 : ∀ z, Measurable fun x => w z * ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 :=
    fun z => measurable_const.mul ((hm z).pow_const 2)
  have h2 : Measurable fun x => ∑' z, w z * ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 :=
    Measurable.tsum h3
  rw [lintegral_const_mul _ h2, lintegral_tsum fun z => (h3 z).aemeasurable, sq, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [lintegral_const_mul _ ((hm z).pow_const 2)]
  refine mul_le_mul' le_rfl ?_
  simpa only [ENNReal.rpow_two] using hc n S E K U hK hE z

end HDHC.W8
