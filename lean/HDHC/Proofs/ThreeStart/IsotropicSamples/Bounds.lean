module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.Variance
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Numbers
public import HDHC.Statements.ThreeStart.StartVoltage

/-!
# Isotropic averages: one component, all radii

Target `IsotropicSamples.Stmt`. For `r ≤ U²` the energy of the solution is enough; for `r > U²` it
is compared with the massive voltage at the first dyadic time `t ≥ T₀ (r / U²)²`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

variable {n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst}
  {K U cS : ℝ} {u₀ : Sample 3 S → Contact 3 n → ℝ} {F : Finset (Fin 3 → ℤ)}
  {θ : (Fin 3 → ℤ) → ℝ}

theorem nearWeight_zero (x : Sample 3 S) :
    E.nearWeight 0 x = ENNReal.ofReal (E.weights x 0) := by
  have : latticeBox 0 (0 : Fin 3 → ℤ) = {0} := by
    ext z
    simp only [W3.mem_latticeBox, Finset.mem_singleton, funext_iff, Pi.zero_apply]
    exact forall_congr' fun i => by push_cast; omega
  rw [WalkEnv.nearWeight, this, Finset.sup_singleton]

theorem component_bounds (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hU : 1 ≤ U) (hcS : 1 ≤ cS)
    {r C₀ δ a σ δ₁ csv c4 k0 clv cm Θ Θ2 N0 p0 : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ} {p : Vec 3}
    (hr : 1 ≤ r) (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (ha2 : 1 - 2 * a ≤ δ / 8) (haσ : a < σ) (hk00 : 0 ≤ k0) (hp0 : 1 ≤ p0) (hΘ20 : 0 ≤ Θ2)
    (hcm1 : (⌈72 * (C₀ + 2) * Θ2⌉₊ : ℝ) + (20 * k0 + clv + (1 + 20 * k0) * (δ / 16)) + 1 ≤ cm)
    (hcm2 : (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + cw a cS 0 (δ / 8) + 1 ≤ cm)
    (H : IsIterationLimit E K U σ (((2 * K) ^ k0) ^ (20 : ℝ) * U ^ (5 : ℝ)) p csv cw δ₁ c4 u₀)
    (hstat : HasStationaryDiff E.law u₀)
    (hZ0p : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≤ ENNReal.ofReal N0 * E.meanEnergy u₀)
    {L : ℕ} {lo : Fin 3 → ℤ} (hF : F = cubeCells lo L)
    (hLr : (L : ℝ) ≤ (C₀ + 1) * r) (hθ1 : ∑ z ∈ F, |θ z| ≤ Θ)
    (hθ2 : ∑ z ∈ F, θ z ^ 2 ≤ Θ2 * (r ^ 3)⁻¹)
    (hlv : ∀ (t : ℝ) (a' c' : (Fin 3 → ℤ) → Vec 3), U ≤ t → (L : ℝ) ≤ (C₀ + 1) * t →
      Observation.SupportedIn (↑(cubeCells lo L)) (Observation.flux a' c') →
      MemLp (E.observe U p t (Observation.flux a' c')) 2 E.law ∧
        ProbabilityTheory.evariance (E.observe U p t (Observation.flux a' c')) E.law ≤
          lossFactor K t clv (δ / 16) *
            ENNReal.ofReal (U * (t * (1 + L / √t)) *
              ∑ z ∈ cubeCells lo L, (vecNormSq (a' z) + vecNormSq (c' z))) * E.slopeEnergy p t)
    (haff : ∀ t : ℝ, 1 ≤ t → (∀ y, Measurable fun x => E.corr p t x y) ∧
      HasStationaryDiff E.law (E.volt p t))
    (c : Sampled E U cS u₀ F θ) :
    ∫⁻ x, c.dev x ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 * (U * min 1 (U ^ 2 / r))) *
          E.meanEnergy u₀ ∧
      lqNorm p0 c.dev E.law ≤ ENNReal.ofReal (4 * Θ ^ 2 * cS * U * N0) * E.meanEnergy u₀ := by
  have := hE.isProbabilityMeasure
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have hUr : 1 ≤ U * r := one_le_mul_of_one_le_of_one_le hU hr
  have hUr0 : (0 : ℝ) < U * r := zero_lt_one.trans_le hUr
  have hcS0 : (0 : ℝ) ≤ cS := zero_le_one.trans hcS
  have hu₀m := H.measurable
  have hetop : E.meanEnergy u₀ ≠ ∞ := H.energy_lt_top.ne
  have hZ0fin : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≠ ∞ :=
    (hZ0p.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hetop.lt_top)).ne
  constructor
  swap
  · refine (c.lqNorm_dev hE hu₀m hstat hθ1 hp0 hZ0fin).trans ?_
    refine (mul_le_mul_right hZ0p _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hw := H.weighted a cS (δ / 8) 0 ha0 haσ hcS (by positivity)
  have hmin0 : 0 ≤ U * min 1 (U ^ 2 / r) :=
    mul_nonneg hU0.le (le_min zero_le_one (div_nonneg (sq_nonneg _) hr0.le))
  have hc0 : (0 : ℝ) ≤ (2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hUr0.le _))
      (by norm_num)
  by_cases hrU : r ≤ U ^ 2
  · -- small radii
    have hmin : min (1 : ℝ) (U ^ 2 / r) = 1 := min_eq_left ((one_le_div hr0).2 hrU)
    have h2 : lqNorm 1 (wEnergy E cS u₀ 0) E.law ≤
        ENNReal.ofReal ((2 * K) ^ cw a cS 0 (δ / 8) * U ^ (δ / 8)) * E.meanEnergy u₀ := by
      have h3 := hw.2
      simp only [nearWeight_zero] at h3
      simp only [lqNorm, div_one, ENNReal.rpow_one]
      exact h3
    have h4 := c.lqNorm_dev hE hu₀m hstat hθ1 le_rfl (h2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hetop.lt_top)).ne
    have h5 : lqNorm 1 c.dev E.law = ∫⁻ x, c.dev x ∂E.law := by
      simp only [lqNorm, div_one, ENNReal.rpow_one]
    rw [h5] at h4
    refine h4.trans ((mul_le_mul_right h2 _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hmin, mul_one]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (small_radius_numbers hK hU hr hδ hcm2)) _
  -- large radii
  have hrU' : U ^ 2 < r := not_le.1 hrU
  have hmin : min (1 : ℝ) (U ^ 2 / r) = U ^ 2 / r := min_eq_right ((div_le_one hr0).2 hrU'.le)
  set T0 : ℝ := ((2 * K) ^ k0) ^ (20 : ℝ) * U ^ (5 : ℝ) with hT0
  have hBk201 : 1 ≤ ((2 * K) ^ k0) ^ (20 : ℝ) :=
    Real.one_le_rpow (Real.one_le_rpow h2K hk00) (by norm_num)
  have hU5 : U ^ (5 : ℝ) = U ^ 5 := by exact_mod_cast Real.rpow_natCast U 5
  set x0 : ℝ := (r / U ^ 2) ^ 2 with hx0
  have hx01 : 1 ≤ x0 := one_le_pow₀ ((one_le_div (by positivity)).2 hrU'.le)
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, x0 ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * x0 := by
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hx01 one_lt_two
    exact ⟨j + 1, hj'.le, by rw [pow_succ']; linarith⟩
  set t : ℝ := dyadicTime T0 j with ht
  have hT00 : 0 < T0 := mul_pos (zero_lt_one.trans_le hBk201) (Real.rpow_pos_of_pos hU0 _)
  have htx : x0 * T0 ≤ t := mul_le_mul_of_nonneg_right hj1 hT00.le
  have htx' : t ≤ 2 * x0 * T0 := mul_le_mul_of_nonneg_right hj2 hT00.le
  have hUr2 : U * r ^ 2 ≤ x0 * T0 := by
    have h1 : x0 * U ^ 5 = U * r ^ 2 := by rw [hx0]; field_simp
    have h2 : U ^ 5 ≤ T0 := by
      rw [hT0, hU5]
      exact le_mul_of_one_le_left (by positivity) hBk201
    exact h1.symm.le.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hx01))
  have hrt2 : r ^ 2 ≤ t := (le_mul_of_one_le_left (sq_nonneg r) hU).trans (hUr2.trans htx)
  have htU : U ≤ t :=
    (le_mul_of_one_le_right hU0.le (one_le_pow₀ hr)).trans (hUr2.trans htx)
  have ht1 : 1 ≤ t := hU.trans htU
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht1
  have htup : t ≤ 2 * ((2 * K) ^ k0) ^ (20 : ℝ) * U * r ^ 2 := by
    refine htx'.trans_eq ?_
    rw [hT0, hU5, hx0]
    field_simp
  have hrt : r ≤ t := le_trans (le_self_pow₀ hr two_ne_zero) hrt2
  have hLt : (L : ℝ) ≤ (C₀ + 1) * t := hLr.trans (mul_le_mul_of_nonneg_left hrt (by linarith))
  have hsupp : (Observation.flux c.ad c.cd).SupportedIn (cubeCells lo L) :=
    fun z hz => c.support z (by rw [hF]; exact hz)
  obtain ⟨hXL2, hXvar⟩ := hlv t c.ad c.cd htU hLt hsupp
  obtain ⟨hcorr, hvst⟩ := haff t ht1
  have hvm : ∀ y, Measurable fun x => E.volt p t x y := by
    intro y
    have : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point := by
      funext x; simp [WalkEnv.corr]
    rw [this]
    exact (hcorr y).add_const _
  have hD : (0 : ℝ) ≤ (2 * K) ^ cw a cS 0 (δ / 8) * U ^ (δ / 8) * 2 ^ (-(a * j)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))
      (Real.rpow_nonneg zero_le_two _)
  have hwE : lqNorm 1 (wEnergy E cS (fun x => u₀ x - E.volt p t x) 0) E.law ≤
      ENNReal.ofReal ((2 * K) ^ cw a cS 0 (δ / 8) * U ^ (δ / 8) * 2 ^ (-(a * j))) *
        E.meanEnergy u₀ := by
    have h1 := hw.1 j
    simp only [lqNorm, div_one, ENNReal.rpow_one]
    refine le_trans (lintegral_mono fun x => ?_) h1
    rw [nearWeight_zero]
    refine mul_le_mul_right (le_trans (le_of_eq ?_) le_self_add) _
    congr 1
    have h2 : (fun y => E.volt p (dyadicTime T0 j) x y - u₀ x y) = -(u₀ x - E.volt p t x) := by
      rw [neg_sub]
      rfl
    have h3 : cellVolt (-(u₀ x - E.volt p t x)) 0 = -cellVolt (u₀ x - E.volt p t x) 0 := rfl
    rw [h2]
    simp only [cellE, h3, energy, pairing_eq_dotProduct, mulVec_neg, neg_dotProduct_neg]
  have h1 := c.lintegral_dev_le hE hK hcS0 hU0 hu₀m hstat hr0 hΘ20 hθ1 hθ2 ht0 hF hXL2 hXvar
    hetop (H.energy_le j) hvm hvst hD hwE hp0 hZ0fin
  refine h1.trans ?_
  have h2 := large_radius_numbers (L := L) (j := j) (t := t) (clv := clv)
    (w1 := cw a cS 0 (δ / 8)) (cS := cS) (Θ := Θ) (Θ2 := Θ2) (cm := cm)
    (ev := (E.meanEnergy u₀).toReal) hK hU hr hrU' hC₀ hδ ha0 ha1 ha2 hcS0 hΘ20
    ENNReal.toReal_nonneg hrt2 htup hLr hj1 hcm1 hcm2
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [hmin, ENNReal.ofReal_mul (mul_nonneg hc0 (mul_nonneg hU0.le
      (div_nonneg (sq_nonneg _) hr0.le))), ENNReal.ofReal_toReal hetop]

end HDHC.IsotropicT1
