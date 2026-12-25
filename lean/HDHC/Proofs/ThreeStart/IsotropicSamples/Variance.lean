module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.Sampled

/-!
# Isotropic averages: large radii

Target `IsotropicSamples.Stmt`. The average is compared with the one of the massive voltage `u_t`,
whose variance is that of T3.2.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

variable {n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst}
  {K U cS : ℝ} {u₀ : Sample 3 S → Contact 3 n → ℝ} {F : Finset (Fin 3 → ℤ)}
  {θ : (Fin 3 → ℤ) → ℝ}

theorem Sampled.lintegral_dev_le (c : Sampled E U cS u₀ F θ) (hE : E.IsEnvironment s K U)
    (hK : 1 ≤ K) (hcS0 : 0 ≤ cS) (hU0 : 0 < U) (hu₀m : ∀ y, Measurable fun x => u₀ x y)
    (hstat : HasStationaryDiff E.law u₀) {Θ Θ2 r : ℝ} (hr0 : 0 < r) (hΘ20 : 0 ≤ Θ2)
    (hθ1 : ∑ z ∈ F, |θ z| ≤ Θ) (hθ2 : ∑ z ∈ F, θ z ^ 2 ≤ Θ2 * (r ^ 3)⁻¹)
    {p : Vec 3} {t : ℝ} (ht0 : 0 < t) {L : ℕ} {lo : Fin 3 → ℤ} (hF : F = cubeCells lo L)
    {clv δ' : ℝ} (hXL2 : MemLp (E.observe U p t (Observation.flux c.ad c.cd)) 2 E.law)
    (hXvar : ProbabilityTheory.evariance (E.observe U p t (Observation.flux c.ad c.cd)) E.law ≤
      lossFactor K t clv δ' *
        ENNReal.ofReal (U * (t * (1 + L / √t)) *
          ∑ z ∈ cubeCells lo L, (vecNormSq (c.ad z) + vecNormSq (c.cd z))) * E.slopeEnergy p t)
    {e : ℝ≥0∞} (hetop : e ≠ ∞) (hslope : E.slopeEnergy p t ≤ 3 * e)
    (hvm : ∀ y, Measurable fun x => E.volt p t x y)
    (hvst : HasStationaryDiff E.law (E.volt p t)) {D : ℝ} (hD : 0 ≤ D)
    (hwE : lqNorm 1 (wEnergy E cS (fun x => u₀ x - E.volt p t x) 0) E.law ≤ ENNReal.ofReal D * e)
    {p0 : ℝ} (hp0 : 1 ≤ p0) (hfin : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≠ ∞) :
    ∫⁻ x, c.dev x ∂E.law ≤ ENNReal.ofReal
      (2 * (U * ((2 * K) ^ clv * t ^ δ' * (U * (t * (1 + L / √t)) * (Θ2 * (r ^ 3)⁻¹)) *
          (3 * e.toReal))) + 2 * (Θ ^ 2 * (cS * U * D) * e.toReal)) := by
  have := hE.isProbabilityMeasure
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set w : Sample 3 S → Contact 3 n → ℝ := fun x => u₀ x - E.volt p t x with hw
  have hwm : ∀ y, Measurable fun x => w x y := fun y => (hu₀m y).sub (hvm y)
  have hwst : HasStationaryDiff E.law w := by
    intro z
    filter_upwards [hstat z, hvst z] with x h1 h2 y y'
    have h3 := h1 y y'
    have h4 := h2 y y'
    simp only [hw, Pi.sub_apply]
    linarith
  have Ym : ∀ z, Measurable fun x => c.Y x (u₀ x) z := c.meas u₀ hu₀m
  set V : Sample 3 S → ℝ := fun x => ∑ z ∈ F, θ z * c.Y x (u₀ x) z with hV
  set Xt : Sample 3 S → ℝ := fun x => √U * E.observe U p t (Observation.flux c.ad c.cd) x with hXt
  have hXt2 : MemLp Xt 2 E.law := hXL2.const_mul _
  have hYL2 : ∀ z, MemLp (fun x => c.Y x (u₀ x) z) 2 E.law := by
    intro z
    refine (memLp_two_iff_integrable_sq (Ym z).aestronglyMeasurable).2
      ⟨((Ym z).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    have h1 : lqNorm p0 (fun x => ENNReal.ofReal (c.Y x (u₀ x) z ^ 2)) E.law < ∞ :=
      (c.lqNorm_sample hE hp0 hu₀m hstat z).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)
    exact (lintegral_le_lqNorm ((Ym z).pow_const 2).ennreal_ofReal hp0).trans_lt h1
  have hV2 : MemLp V 2 E.law := memLp_finsetSum F fun z _ => (hYL2 z).const_mul _
  have hVmean : ∫ x, V x ∂E.law = ∑ z ∈ F, θ z * c.m := by
    rw [hV, integral_finsetSum F fun z _ => ((hYL2 z).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul, c.stationary, c.mean]
  have hSV : ∀ x, ∑ z ∈ F, θ z * (c.Y x (u₀ x) z - c.m) = V x - ∫ y, V y ∂E.law := by
    intro x
    rw [hVmean, hV, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hdiff : ∀ x, V x - Xt x = ∑ z ∈ F, θ z * c.Y x (w x) z := by
    intro x
    have h1 : Xt x = ∑ z ∈ F, θ z * c.Y x (E.volt p t x) z := by
      rw [c.observe]
      rfl
    have h2 : ∀ v v' : Contact 3 n → ℝ,
        Observation.fluxValue U (E.field x) c.ad c.cd (v - v') =
          Observation.fluxValue U (E.field x) c.ad c.cd v -
            Observation.fluxValue U (E.field x) c.ad c.cd v' := by
      intro v v'
      have h3 : ∀ z ∉ F, ∀ q : Contact 3 n → ℝ,
          (E.field x z *ᵥ cellVolt q z) ⬝ᵥ cellFlatVolt (c.ad z) +
            (√U)⁻¹ * (flatCurrent (c.cd z) ⬝ᵥ cellVolt q z) = 0 := by
        intro z hz q
        have h4 : (cellFlatVolt (c.ad z) : Terminal 3 n → ℝ) = 0 := by
          funext b; simp [cellFlatVolt, vecDot, (c.support z hz).1]
        have h5 : (flatCurrent (c.cd z) : Terminal 3 n → ℝ) = 0 := by
          funext b; simp [flatCurrent, vecDot, (c.support z hz).2]
        simp [h4, h5]
      simp only [Observation.fluxValue]
      rw [tsum_eq_sum (s := F) fun z hz => h3 z hz _,
        tsum_eq_sum (s := F) fun z hz => h3 z hz _,
        tsum_eq_sum (s := F) fun z hz => h3 z hz _, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h6 : cellVolt (v - v') z = cellVolt v z - cellVolt v' z := rfl
      rw [h6, mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    have h7 : w x = u₀ x - E.volt p t x := rfl
    rw [h1, hV]
    simp only
    rw [c.observe x (w x), h7, h2, mul_sub, ← c.observe, ← c.observe]
  have hrem : ∫ x, (V x - Xt x) ^ 2 ∂E.law ≤
      Θ ^ 2 * (cS * U * D) * e.toReal := by
    have hy : ∀ z, Measurable fun x => c.Y x (w x) z := c.meas w hwm
    have h1 := lqNorm_sq_sum_le (μ := E.law) (q := 1) F θ (y := fun z x => c.Y x (w x) z) (Θ := Θ)
      (M := ENNReal.ofReal (cS * U) * (ENNReal.ofReal D * e)) hθ1 hy le_rfl
      (fun z _ => (c.lqNorm_sample hE le_rfl hwm hwst z).trans (mul_le_mul_right hwE _))
    simp only [lqNorm, div_one, ENNReal.rpow_one] at h1
    have h2 : Integrable (fun x => (V x - Xt x) ^ 2) E.law := (hV2.sub hXt2).integrable_sq
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hcS0 hU0.le) hD)) ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    refine le_trans (le_of_eq (lintegral_congr fun x => by rw [hdiff])) (h1.trans_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hcS0 hU0.le) hD)),
      ENNReal.ofReal_mul (sq_nonneg Θ), ENNReal.ofReal_mul (mul_nonneg hcS0 hU0.le),
      ENNReal.ofReal_toReal hetop]
    ring
  -- the variance
  have hvar : ∫ x, (Xt x - ∫ y, Xt y ∂E.law) ^ 2 ∂E.law ≤
      U * ((2 * K) ^ clv * t ^ δ' *
        (U * (t * (1 + L / √t)) * (Θ2 * (r ^ 3)⁻¹)) * (3 * e.toReal)) := by
    have h1 : ∫ x, (Xt x - ∫ y, Xt y ∂E.law) ^ 2 ∂E.law =
        U * ProbabilityTheory.variance (E.observe U p t (Observation.flux c.ad c.cd)) E.law := by
      rw [ProbabilityTheory.variance_eq_integral hXL2.aemeasurable, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hXt, integral_const_mul]
      rw [← mul_sub, mul_pow, Real.sq_sqrt hU0.le]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hU0.le
    have h2 : ∑ z ∈ cubeCells lo L, (vecNormSq (c.ad z) + vecNormSq (c.cd z)) ≤
        Θ2 * (r ^ 3)⁻¹ := by
      simp only [c.norm]
      rw [← hF]
      exact hθ2
    have hf0 : (0 : ℝ) ≤ (2 * K) ^ clv * t ^ δ' :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
    have hg0 : (0 : ℝ) ≤ U * (t * (1 + L / √t)) :=
      mul_nonneg hU0.le (mul_nonneg ht0.le
        (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))))
    have hh0 : (0 : ℝ) ≤ Θ2 * (r ^ 3)⁻¹ := mul_nonneg hΘ20 (by positivity)
    have h3 := hXvar.trans (mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h2 hg0)) _) hslope)
    have h4 : 3 * e = ENNReal.ofReal (3 * e.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hetop, ENNReal.ofReal_ofNat]
    rw [h4, lossFactor, ← ENNReal.ofReal_mul hf0,
      ← ENNReal.ofReal_mul (mul_nonneg hf0 (mul_nonneg hg0 hh0))] at h3
    refine ENNReal.toReal_le_of_le_ofReal ?_ h3
    exact mul_nonneg (mul_nonneg hf0 (mul_nonneg hg0 hh0))
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  -- together
  have hmain := integral_sq_sub_le hV2 hXt2
  have hSint : Integrable (fun x => (V x - ∫ y, V y ∂E.law) ^ 2) E.law :=
    (hV2.sub (memLp_const _)).integrable_sq
  have h1 : ∫⁻ x, c.dev x ∂E.law =
      ENNReal.ofReal (∫ x, (V x - ∫ y, V y ∂E.law) ^ 2 ∂E.law) := by
    rw [ofReal_integral_eq_lintegral_ofReal hSint
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact lintegral_congr fun x => by rw [Sampled.dev, hSV]
  rw [h1]
  refine ENNReal.ofReal_le_ofReal (hmain.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hvar zero_le_two)
    (mul_le_mul_of_nonneg_left hrem zero_le_two)

end HDHC.IsotropicT1
