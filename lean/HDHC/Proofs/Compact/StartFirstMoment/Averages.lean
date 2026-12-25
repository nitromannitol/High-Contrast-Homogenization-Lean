module

public import HDHC.Proofs.Compact.ResidualVoltage.Cutoff
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Compact.FlatPriceMoments.Moments
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Averages of a random field, and weights of arbitrary cells

Helpers for node C12. Jensen and Tonelli for averages of a field over deterministic measures, the
average over the segments of a mean, and (6.16) for the weight of one cell.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K9

variable {d : ℕ}

/-! ## Jensen and Tonelli -/

theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ y, f y ∂μ) ^ p ≤ μ Set.univ ^ (p - 1) * ∫⁻ y, f y ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q := Real.conjExponent p with hq
  have hp0 : 0 < p := hpq.pos
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  have e : 1 / q * p = p - 1 := by
    rw [hq, Real.conjExponent]
    field_simp [hp0.ne', (sub_pos.2 hp1).ne']
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, e, mul_comm]

theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ y, f y ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ y, f y ^ 2 ∂μ := by
  have h := rpow_lintegral_le (μ := μ) one_le_two hf
  norm_num only [ENNReal.rpow_two] at h
  rwa [ENNReal.rpow_one] at h

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {Q : Measure Ω} [SFinite Q]

/-- The weighted mean of an average is at most the mass times the bound at the points. -/
theorem lintegral_mul_average_le {ν : Measure β} [SFinite ν] {h : Ω → ℝ≥0∞} (hh : Measurable h)
    {G : Ω → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {B : ℝ≥0∞}
    (hB : ∀ b, ∫⁻ x, h x * G x b ∂Q ≤ B) :
    ∫⁻ x, h x * ∫⁻ b, G x b ∂ν ∂Q ≤ B * ν Set.univ := by
  have e : ∀ x, h x * ∫⁻ b, G x b ∂ν = ∫⁻ b, h x * G x b ∂ν := fun x =>
    (lintegral_const_mul _ (hG.comp measurable_prodMk_left)).symm
  simp only [e]
  rw [lintegral_lintegral_swap (f := fun x b => h x * G x b)
    ((hh.comp measurable_fst).mul hG).aemeasurable]
  refine (lintegral_mono hB).trans_eq ?_
  rw [lintegral_const]

/-- Minkowski for an average with a probability measure. -/
theorem lqNorm_average_le {ν : Measure β} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    {G : Ω → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {B : ℝ≥0∞}
    (hB : ∀ b, lqNorm p (fun x => G x b) Q ≤ B) :
    lqNorm p (fun x => ∫⁻ b, G x b ∂ν) Q ≤ B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hBp : ∀ b, ∫⁻ x, G x b ^ p ∂Q ≤ B ^ p := fun b => by
    have h := ENNReal.rpow_le_rpow (hB b) hp0.le
    rwa [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
  have h1 : ∫⁻ x, (∫⁻ b, G x b ∂ν) ^ p ∂Q ≤ B ^ p := by
    have h2 : ∀ x, (∫⁻ b, G x b ∂ν) ^ p ≤ ∫⁻ b, G x b ^ p ∂ν := fun x => by
      have h := rpow_lintegral_le (μ := ν) hp
        (hG.comp (measurable_prodMk_left (x := x))).aemeasurable
      rwa [measure_univ, ENNReal.one_rpow, one_mul] at h
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_lintegral_swap (f := fun x b => G x b ^ p) (hG.pow_const p).aemeasurable]
    refine (lintegral_mono hBp).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-! ## The average over segments -/

/-- The density of the mean at the length `l`. -/
noncomputable def density (χ : Vec d → ℝ) (l : ℝ) (y : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((l • (1 : Mat d)).det⁻¹ * χ ((l • (1 : Mat d))⁻¹ *ᵥ y))

theorem det_smul_one (l : ℝ) : (l • (1 : Mat d)).det = l ^ d := by
  rw [det_smul, det_one, mul_one, Fintype.card_fin]

theorem inv_smul_one {l : ℝ} (hl : l ≠ 0) : (l • (1 : Mat d))⁻¹ = l⁻¹ • 1 := by
  refine inv_eq_right_inv ?_
  rw [smul_mul, one_mul, smul_smul, mul_inv_cancel₀ hl, one_smul]

theorem posDef_smul_one {l : ℝ} (hl : 0 < l) : (l • (1 : Mat d)).PosDef :=
  PosDef.one.smul hl

theorem density_eq {χ : Vec d → ℝ} {l : ℝ} (hl : 0 < l) (y : Vec d) :
    density χ l y = ENNReal.ofReal ((l ^ d)⁻¹ * χ (l⁻¹ • y)) := by
  rw [density, det_smul_one, inv_smul_one hl.ne', smul_mulVec, one_mulVec]

theorem measurable_density {χ : Vec d → ℝ} (hχ : IsBump χ) (l : ℝ) :
    Measurable (density χ l) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.const_mul ?_ _)
  exact hχ.contDiff.continuous.measurable.comp
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toLin' ((l • (1 : Mat d))⁻¹))).measurable

theorem lintegral_density {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) :
    ∫⁻ y, density χ l y = 1 := by
  have h0 : (0 : ℝ) ≤ (l ^ d)⁻¹ := by positivity
  have hfr : Module.finrank ℝ (Vec d) = d := by simp
  have hχi : Integrable χ := integrable_of_bump hχ
  have hi : Integrable fun y : Vec d => χ (l⁻¹ • y) := hχi.comp_smul (inv_ne_zero hl.ne')
  simp only [density_eq hl]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (ae_of_all _ fun y => mul_nonneg h0 (hχ.nonneg _)), integral_const_mul,
    Measure.integral_comp_inv_smul volume χ l, hfr, hχ.integral, smul_eq_mul, mul_one,
    abs_of_pos (pow_pos hl d), inv_mul_cancel₀ (pow_pos hl d).ne', ENNReal.ofReal_one]

theorem norm_le_of_density_ne {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) {y : Vec d}
    (h : density χ l y ≠ 0) : vecNormSq y ≤ l ^ 2 := by
  rw [density_eq hl] at h
  have h1 : χ (l⁻¹ • y) ≠ 0 := fun h0 => h (by simp [h0])
  have h2 := norm_le_one_of_bump hχ h1
  have e : vecNormSq (l⁻¹ • y) = (l ^ 2)⁻¹ * vecNormSq y := by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rwa [e, inv_mul_le_iff₀ (pow_pos hl 2), mul_one] at h2

/-- `κ(y) dy ds` on `ℝ^d × [0, 1]`. -/
noncomputable def segMeasure (χ : Vec d → ℝ) (l : ℝ) : Measure (Vec d × ℝ) :=
  (volume.withDensity (density χ l)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

theorem isProbabilityMeasure_density {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (volume.withDensity (density χ l)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_density hχ hl]⟩

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

theorem isProbabilityMeasure_segMeasure {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (segMeasure χ l) := by
  have := isProbabilityMeasure_density hχ hl
  unfold segMeasure
  infer_instance

instance (χ : Vec d → ℝ) (l : ℝ) : SFinite (segMeasure χ l) := by
  unfold segMeasure; infer_instance

theorem measurable_segPoint (p : Vec d) :
    Measurable fun q : Vec d × ℝ => p - q.2 • q.1 :=
  (continuous_const.sub (continuous_snd.smul continuous_fst)).measurable

/-- An inequality at almost every point holds at almost every point of the segments. -/
theorem ae_segMeasure (χ : Vec d → ℝ) (l : ℝ) (p : Vec d) {P : Vec d → Prop}
    (h : ∀ᵐ y ∂(volume : Measure (Vec d)), P y) :
    ∀ᵐ q ∂segMeasure χ l, P (p - q.2 • q.1) := by
  set N := toMeasurable volume {y | ¬ P y} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hpre : MeasurableSet ((fun q : Vec d × ℝ => p - q.2 • q.1) ⁻¹' N) :=
    measurable_segPoint p hNm
  refine ae_iff.2 (measure_mono_null (t := (fun q : Vec d × ℝ => p - q.2 • q.1) ⁻¹' N)
    (fun q hq => subset_toMeasurable volume {y | ¬ P y} hq) ?_)
  rw [segMeasure, Measure.prod_apply_symm hpre]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with s hs
  refine withDensity_absolutelyContinuous volume (density χ l) ?_
  have e : (fun y => (y, s)) ⁻¹' ((fun q : Vec d × ℝ => p - q.2 • q.1) ⁻¹' N) =
      (fun y : Vec d => s • y) ⁻¹' ((fun w => p - w) ⁻¹' N) := rfl
  rw [e, Measure.addHaar_preimage_smul volume hs]
  have h2 : volume ((fun w : Vec d => p - w) ⁻¹' N) = 0 := by
    rw [(Measure.measurePreserving_sub_left volume p).measure_preimage hNm.nullMeasurableSet]
    exact hN0
  rw [h2, mul_zero]

/-- The average of a field over the segments of the mean. -/
noncomputable def segAvg (χ : Vec d → ℝ) (l : ℝ) (G : Vec d → ℝ≥0∞) (p : Vec d) : ℝ≥0∞ :=
  ∫⁻ q, G (p - q.2 • q.1) ∂segMeasure χ l

theorem lintegral_density_segment {χ : Vec d → ℝ} (hχ : IsBump χ) (l : ℝ) {G : Vec d → ℝ≥0∞}
    (hG : Measurable G) (p : Vec d) :
    ∫⁻ y, density χ l y * ∫⁻ s in Set.Icc (0 : ℝ) 1, G (p - s • y) = segAvg χ l G p := by
  have hm : Measurable fun q : Vec d × ℝ => G (p - q.2 • q.1) := hG.comp (measurable_segPoint p)
  rw [segAvg, segMeasure, lintegral_prod _ hm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density hχ l) hm.lintegral_prod_right']
  rfl

theorem measurable_segAvg (χ : Vec d → ℝ) (l : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    Measurable fun q : Ω × Vec d => segAvg χ l (G q.1) q.2 := by
  have h2 : Measurable fun r : (Ω × Vec d) × (Vec d × ℝ) => (r.1.1, r.1.2 - r.2.2 • r.2.1) := by
    have h3 : Continuous fun r : Vec d × (Vec d × ℝ) => r.1 - r.2.2 • r.2.1 :=
      continuous_fst.sub
        ((continuous_snd.comp continuous_snd).smul (continuous_fst.comp continuous_snd))
    exact (measurable_fst.comp measurable_fst).prodMk
      (h3.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h : Measurable fun r : (Ω × Vec d) × (Vec d × ℝ) => G r.1.1 (r.1.2 - r.2.2 • r.2.1) :=
    hG.comp h2
  exact h.lintegral_prod_right'

/-! ## The weight of one cell -/

/-- (6.16) for one cell: a variable with a polynomial moment keeps its mean, up to a loss. -/
theorem weighted_le (d : ℕ) (s : WalkConst) (a b p₀ δ : ℝ) (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 1 < p₀) (hδ : 0 < δ) : ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (z : Fin d → ℤ) (Z : Sample d S → ℝ≥0∞),
      Measurable Z → lqNorm p₀ Z E.law ≤ ENNReal.ofReal ((2 * K * U) ^ b) →
      ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ a * Z x ∂E.law ≤
        lossFactor K U c δ * (∫⁻ x, Z x ∂E.law + ENNReal.ofReal U⁻¹) := by
  obtain ⟨c, q', h⟩ := LossMoments.proof d s a b p₀ 1 δ hd ha hb hp le_rfl hδ
  refine ⟨c, fun n S _ _ E K U hK hU hE z Z hZ hN => ?_⟩
  have hcard : ((({z} : Finset (Fin d → ℤ))).card : ℝ) ≤ (2 * K * U) ^ b := by
    rw [Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by nlinarith) (zero_le_one.trans hb)
  have h1 := ((h n S E K U hK hU hE U {z} hU hcard).2.2 Z 1 hZ (by rwa [mul_one])).1
  rw [mul_one, Real.rpow_neg_one] at h1
  simpa only [Finset.sup_singleton] using h1

/-! ## Loss factors -/

theorem lossFactor_mul {K U : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (c c' δ δ' : ℝ) :
    lossFactor K U c δ * lossFactor K U c' δ' = lossFactor K U (c + c') (δ + δ') := by
  have h2 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  rw [lossFactor, lossFactor, lossFactor, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_add h2, Real.rpow_add hU0]
  congr 1
  ring

theorem lossFactor_mono {K U : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) {c c' δ δ' : ℝ} (hc : c ≤ c')
    (hδ : δ ≤ δ') : lossFactor K U c δ ≤ lossFactor K U c' δ' := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hc)
    (Real.rpow_le_rpow_of_exponent_le hU hδ) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _))

theorem one_le_lossFactor {K U c δ : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    1 ≤ lossFactor K U c δ := by
  rw [lossFactor, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) hc) (Real.one_le_rpow hU hδ))

/-- A constant is absorbed in the power of `2 K`. -/
theorem ofReal_le_lossFactor {K U C : ℝ} (hK : 1 ≤ K) (_hU : 1 ≤ U) :
    ENNReal.ofReal C ≤ lossFactor K U (max C 0) 0 := by
  rw [lossFactor, Real.rpow_zero, mul_one]
  refine ENNReal.ofReal_le_ofReal ((le_max_left C 0).trans ?_)
  have h2 : (2 : ℝ) ^ max C 0 ≤ (2 * K) ^ max C 0 :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (le_max_right _ _)
  refine le_trans ?_ h2
  rcases le_total (max C 0) 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow one_le_two (le_max_right _ _))
  · have h3 := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) h1
    norm_num at h3
    linarith

end HDHC.K9
