module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.Sampled

/-!
# Isotropic averages: the higher moment of the weighted energy

Target `IsotropicSamples.Stmt`: Hoelder between the higher integrability of the energy and the
moments of the weights.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

variable {n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst}
  {K U cS : ℝ} {u₀ : Sample 3 S → Contact 3 n → ℝ}

theorem lqNorm_wEnergy_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hU : 1 ≤ U) (hcS : 1 ≤ cS)
    (hu₀m : ∀ y, Measurable fun x => u₀ x y) {δ₁ c4 p0 r2 : ℝ} (hδ₁ : 0 < δ₁)
    (hp0 : p0 = 1 + δ₁ / 2) (hr2 : r2 = p0 * (1 + δ₁) / (δ₁ / 2)) {e : ℝ≥0∞} (hetop : e ≠ ∞)
    (hee : e = ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (u₀ x)) ∂E.law)
    (hhigh : e ≠ 0 → ∫⁻ x, (ENNReal.ofReal (cellE (E.field x) 0 (u₀ x)) / e) ^ (1 + δ₁) ∂E.law ≤
      ENNReal.ofReal ((2 * K * U) ^ c4)) :
    lqNorm p0 (wEnergy E cS u₀ 0) E.law ≤
      ENNReal.ofReal ((2 * K * U) ^ (c4 / (1 + δ₁)) * (2 * K) ^ (s.cH (cS * r2) / r2)) * e := by
  have := hE.isProbabilityMeasure
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2KU0 : (0 : ℝ) < 2 * K * U := mul_pos h2K0 (zero_lt_one.trans_le hU)
  have hp01 : 1 < p0 := by rw [hp0]; linarith
  have hr21 : 1 ≤ r2 := by
    rw [hr2, one_le_div (by positivity)]
    have : δ₁ / 2 ≤ 1 + δ₁ := by linarith
    exact this.trans (le_mul_of_one_le_left (by linarith) hp01.le)
  have hp00 : (0 : ℝ) < p0 := zero_lt_one.trans hp01
  set q1 : ℝ := 1 + δ₁ with hq1
  have hq10 : (0 : ℝ) < q1 := by linarith
  set f : Sample 3 S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (E.field x) 0 (u₀ x)) with hf
  have hfm : Measurable f := (measurable_cellE hE.measurable_map hu₀m 0).ennreal_ofReal
  have h1 : lqNorm q1 f E.law ≤ ENNReal.ofReal ((2 * K * U) ^ (c4 / q1)) * e := by
    by_cases he0 : e = 0
    · have h2 : f =ᵐ[E.law] 0 := (lintegral_eq_zero_iff hfm).1 (by rw [← he0, hee])
      have h3 : ∫⁻ x, f x ^ q1 ∂E.law = 0 := by
        refine (lintegral_congr_ae (h2.mono fun x hx => ?_)).trans lintegral_zero
        rw [hx, Pi.zero_apply, ENNReal.zero_rpow_of_pos hq10]
      rw [lqNorm, h3, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    have h4 := hhigh he0
    have h5 : lqNorm q1 (fun x => e⁻¹ * f x) E.law ≤
        ENNReal.ofReal ((2 * K * U) ^ (c4 / q1)) := by
      have h6 := ENNReal.rpow_le_rpow h4 (show 0 ≤ 1 / q1 by positivity)
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2KU0 _), ← Real.rpow_mul h2KU0.le,
        mul_one_div] at h6
      refine le_trans (le_of_eq ?_) h6
      rw [lqNorm]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [mul_comm, ← div_eq_mul_inv]
    rw [lqNorm_const_mul hfm _ hq10] at h5
    have h7 := mul_le_mul_right h5 e
    rw [← mul_assoc, ENNReal.mul_inv_cancel he0 hetop, one_mul] at h7
    rwa [mul_comm]
  have h8 : lqNorm r2 (fun x => ENNReal.ofReal (E.weights x 0) ^ cS) E.law ≤
      ENNReal.ofReal ((2 * K) ^ (s.cH (cS * r2) / r2)) := by
    have h9 := hE.moment (cS * r2) (one_le_mul_of_one_le_of_one_le hcS hr21)
    have h10 := ENNReal.rpow_le_rpow h9 (show 0 ≤ 1 / r2 by positivity)
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2K0 _), ← Real.rpow_mul h2K0.le,
      mul_one_div] at h10
    refine le_trans (le_of_eq ?_) h10
    rw [lqNorm]
    congr 1
    exact lintegral_congr fun x => (ENNReal.rpow_mul _ _ _).symm
  have hpq : p0 < q1 := by rw [hp0, hq1]; linarith
  have hpqr : 1 / p0 = 1 / q1 + 1 / r2 := by
    rw [hr2]
    have h11 : q1 - p0 = δ₁ / 2 := by rw [hq1, hp0]; ring
    rw [← h11]
    have h12 : q1 - p0 ≠ 0 := by rw [h11]; positivity
    field_simp
    ring
  have h13 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp00 hpq hpqr E.law hfm.aemeasurable
    (measurable_weight_rpow hE cS 0).aemeasurable
  have h14 : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≤ lqNorm q1 f E.law *
      lqNorm r2 (fun x => ENNReal.ofReal (E.weights x 0) ^ cS) E.law := by
    refine le_trans (le_of_eq ?_) h13
    rw [lqNorm]
    congr 2
    funext x
    rw [wEnergy, Pi.mul_apply, mul_comm]
  refine h14.trans ((mul_le_mul' h1 h8).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg h2KU0.le _), mul_right_comm]

theorem hasStationaryDiff_of_sub_linear {μ : Measure (Sample 3 S)} {p : Vec 3}
    {v : Sample 3 S → Contact 3 n → ℝ}
    (hv : HasStationaryDiff μ fun x y => v x y - vecDot p y.point) : HasStationaryDiff μ v := by
  intro z
  filter_upwards [hv z] with x hx y y'
  have h1 := hx y y'
  have h2 : ∀ y : Contact 3 n, (shiftContact z y).point = y.point + intVec z := by
    intro y
    funext i
    simp only [Contact.point, shiftContact, intVec, Pi.add_apply]
    push_cast
    ring
  have h3 : vecDot p (shiftContact z y).point - vecDot p (shiftContact z y').point =
      vecDot p y.point - vecDot p y'.point := by
    simp only [h2, vecDot, Pi.add_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end HDHC.IsotropicT1
