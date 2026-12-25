module

public import HDHC.Statements.Three.MassTestVariance
public import HDHC.Statements.Three.LongRecordProjection
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Proofs.Three.MassTestVariance.TripRecords
public import HDHC.Proofs.Three.MassTestVariance.Pairing

/-!
# The variance of mass averages at finite time

Target `HDHC.MassTestVariance.Stmt`. The average is paired with itself on the records of the walk
with trips. The displacement gives one factor and `LongRecordProjection` the other one; their
product is already the square of the bound, so nothing has to be absorbed.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

namespace H5

/-- The product of the two factors is at most the square of the bound. -/
theorem mass_product_le {K T C δ t R H : ℝ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (e : ℝ≥0∞) :
    (ENNReal.ofReal (2 * t) * e * ENNReal.ofReal R) *
        (lossFactor K T C δ * ENNReal.ofReal (t * R * H ^ 2) * e) ≤
      (lossFactor K T (C / 2 + 1) δ * ENNReal.ofReal (t * R * H) * e) ^ 2 := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : 0 < T := by linarith
  have hsq : 2 * lossFactor K T C δ ≤ lossFactor K T (C / 2 + 1) δ ^ 2 := by
    rw [lossFactor, lossFactor, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((2 * K) ^ (C / 2 + 1)) ^ 2 = (2 * K) ^ C * (2 * K) ^ 2 := by
      rw [← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_natCast (2 * K) 2,
        ← Real.rpow_add h2K0]
      congr 1
      push_cast
      ring
    have h2 : (2 : ℝ) ≤ (2 * K) ^ 2 := by nlinarith
    have h3 : T ^ δ ≤ (T ^ δ) ^ 2 := le_self_pow₀ (Real.one_le_rpow hT hδ) two_ne_zero
    rw [mul_pow, h1]
    calc 2 * ((2 * K) ^ C * T ^ δ) = (2 * K) ^ C * 2 * T ^ δ := by ring
      _ ≤ (2 * K) ^ C * (2 * K) ^ 2 * (T ^ δ) ^ 2 := by gcongr
  have h4 : ENNReal.ofReal (2 * t) * ENNReal.ofReal R * ENNReal.ofReal (t * R * H ^ 2) =
      2 * ENNReal.ofReal (t * R * H) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc (ENNReal.ofReal (2 * t) * e * ENNReal.ofReal R) *
        (lossFactor K T C δ * ENNReal.ofReal (t * R * H ^ 2) * e)
      = (ENNReal.ofReal (2 * t) * ENNReal.ofReal R * ENNReal.ofReal (t * R * H ^ 2)) *
          lossFactor K T C δ * e ^ 2 := by ring
    _ = (2 * lossFactor K T C δ) * ENNReal.ofReal (t * R * H) ^ 2 * e ^ 2 := by
        rw [h4]
        ring
    _ ≤ lossFactor K T (C / 2 + 1) δ ^ 2 * ENNReal.ofReal (t * R * H) ^ 2 * e ^ 2 := by
        gcongr
    _ = _ := by ring

end H5

open H5 in
/-- AC18d(1) from `LongRecordProjection`. -/
theorem MassTestVariance.proof_of (hL : LongRecordProjection.Stmt) : MassTestVariance.Stmt := by
  classical
  intro d 𝔟 E₀ β e m₀ c E M hstd s δ hδ
  obtain ⟨C, hC, hproj⟩ := hL d 𝔟 E₀ β e m₀ hstd.three_le hstd.compare hstd.threshold hstd.shape
    hstd.two_le hstd.compact s c E M 1 δ (max s.k 1) hstd.one_le_class hstd.radius
    hstd.one_le_range le_rfl hδ (le_max_left _ _) (le_max_right _ _)
  refine ⟨C / 2 + 1, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hF r T t ht htT a lo hi hbox hsupp side p W
  have hd : 1 ≤ d := le_trans (by norm_num) hstd.three_le
  have hU : 1 ≤ F.U := hF.level.one_le
  obtain ⟨hr1, hH1⟩ := LongRecord.one_le_visitVolume hd hstd.threshold hstd.shape
    hstd.one_le_class hstd.radius hn hK hF.cellEnv hF.level ht
  have ht₀ : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hr1)
  have ht1 : 1 ≤ t := ht₀.trans ht
  have hT1 : 1 ≤ T := ht1.trans htT
  have hEnv : W.IsEnvironment s K F.U := LongRecord.isEnvironment_sideEnv hF.environment side
  have hlaw : W.law = V.law := by
    change (F.sideEnv V m κ₀ side).law = V.law
    cases side <;> rfl
  have hmass : W.mass = m := by
    change (F.sideEnv V m κ₀ side).mass = m
    cases side <;> rfl
  have hprob : IsProbabilityMeasure V.law := hF.environment.isProbabilityMeasure
  obtain ⟨Ξ, mΞ, ν, hν, P, path, htrip, hone⟩ := exists_trip_records hEnv ht₀ ht
  obtain ⟨hFL, hF0, hpair⟩ := massAverage_pairing hEnv hd hK.le hU p ht1 a (Finset.Icc lo hi)
    hsupp hone
  set R : ℝ := ∑ z ∈ Finset.Icc lo hi, a z ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set H : ℝ := F.visitVolume r t with hHdef
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have htest : F.IsTest side (m₀ + d + 2) r T t (.mass a) (t * R) :=
    .mass a lo hi hbox hsupp
  have hsuppS : (Observation.mass a).SupportedIn (Set.Icc lo hi) := fun z hz =>
    hsupp z fun h => hz (Finset.mem_Icc.1 h)
  have hbox' : ∀ i, (hi i : ℝ) - lo i + 1 ≤ T ^ (1 : ℝ) := fun i => by
    rw [Real.rpow_one]
    exact hbox i
  have hB := hproj n S V K hn hK F m κ₀ hF t ht htT side side (.mass a) (t * R) htest lo hi
    hbox' hsuppS p Ξ ν P path htrip
  have hobs : ∀ x, (F.sideEnv V m κ₀ side).observe F.U p t (.mass a) x =
      W.massAverage p t a x := fun _ => rfl
  have h0 : ∫ x, W.massAverage p t a x ∂V.law = 0 := hlaw ▸ hF0
  simp only [hobs, h0, sub_zero] at hB
  rw [hlaw, hmass] at hpair
  have hvar : evariance (W.massAverage p t a) V.law =
      ∫⁻ x, ENNReal.ofReal (W.massAverage p t a x ^ 2) ∂V.law := by
    rw [evariance, h0]
    exact lintegral_congr fun x => by
      rw [sub_zero, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hvar]
  have h2 := mul_le_mul_right hB
    (ENNReal.ofReal (2 * t) * W.slopeEnergy p t * ENNReal.ofReal R)
  have h3 := h2.trans (mass_product_le hK.le hT1 hδ.le (by linarith) hR0 hH0
    (W.slopeEnergy p t))
  refine hpair.trans ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end HDHC
