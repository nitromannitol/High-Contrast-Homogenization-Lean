import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minkowski's integral inequality

Shared helper for the plane, used (Lemma `l:osc`) and in S23, S28, S33: `‖∫ F(·, z) ν(dz)‖_{L^p(μ)}
≤ ∫ ‖F(·, z)‖_{L^p(μ)} ν(dz)` for `p ≥ 1`.

The proof applies Hölder's inequality to the measure `w ν`, where `w z = ‖F(·, z)‖_{L^p(μ)}`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane.P8

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {ν : Measure Z}
  [SFinite μ] [SFinite ν]

private theorem lintegral_rpow_lintegral_le {f : Ω → Z → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) {p : ℝ} (hp : 1 < p) {w : Z → ℝ≥0∞}
    (hw : w = fun z => (∫⁻ a, f a z ^ p ∂μ) ^ (1 / p)) (hW : ∫⁻ z, w z ∂ν ≠ ∞) :
    ∫⁻ a, (∫⁻ z, f a z ∂ν) ^ p ∂μ ≤ (∫⁻ z, w z ∂ν) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q : ℝ := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp1 : (p - 1) ≠ 0 := (sub_pos.2 hp).ne'
  have hq0 : 0 < q := hpq.symm.pos
  have hfz : ∀ z, Measurable fun a => f a z := fun z => hf.comp measurable_prodMk_right
  have hfa : ∀ a, Measurable fun z => f a z := fun a => hf.comp measurable_prodMk_left
  have hwm : Measurable w := by
    rw [hw]
    exact ((hf.pow_const p).lintegral_prod_left').pow_const _
  have hwp : ∀ z, w z ^ p = ∫⁻ a, f a z ^ p ∂μ := fun z => by
    rw [hw]
    simp only
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hwfin : ∀ᵐ z ∂ν, w z < ∞ := ae_lt_top hwm hW
  have h0 : ∀ᵐ a ∂μ, ∀ᵐ z ∂ν, w z = 0 → f a z = 0 := by
    have hms : MeasurableSet {x : Ω × Z | w x.2 = 0 → f x.1 x.2 = 0} := by
      have : {x : Ω × Z | w x.2 = 0 → f x.1 x.2 = 0} =
          {x | w x.2 = 0}ᶜ ∪ {x | Function.uncurry f x = 0} := by
        ext x
        simp [imp_iff_not_or, Function.uncurry]
      rw [this]
      exact ((hwm.comp measurable_snd) (measurableSet_singleton 0)).compl.union
        (hf (measurableSet_singleton 0))
    refine (Measure.ae_ae_comm hms).2 (ae_of_all _ fun z => ?_)
    by_cases hz : w z = 0
    · have h1 : ∫⁻ a, f a z ^ p ∂μ = 0 := by rw [← hwp, hz, ENNReal.zero_rpow_of_pos hp0]
      filter_upwards [(lintegral_eq_zero_iff ((hfz z).pow_const p)).1 h1] with a ha _
      simpa [ENNReal.rpow_eq_zero_iff, hp0, hp0.not_gt] using ha
    · exact ae_of_all _ fun _ h => absurd h hz
  set g : Ω → Z → ℝ≥0∞ := fun a z => f a z ^ p * w z ^ (1 - p) with hg
  have hgm : Measurable (Function.uncurry g) :=
    (hf.pow_const p).mul ((hwm.comp measurable_snd).pow_const _)
  have hga : ∀ a, Measurable fun z => g a z := fun a => hgm.comp measurable_prodMk_left
  -- Hoelder's inequality for almost every `a`
  have hH : ∀ᵐ a ∂μ, (∫⁻ z, f a z ∂ν) ^ p ≤
      (∫⁻ z, g a z ∂ν) * (∫⁻ z, w z ∂ν) ^ (p - 1) := by
    filter_upwards [h0] with a ha
    have hle : ∀ᵐ z ∂ν, f a z ≤ g a z ^ (1 / p) * w z ^ (1 / q) := by
      filter_upwards [ha, hwfin] with z hz hzt
      by_cases hz0 : w z = 0
      · simp [hz hz0]
      have e1 : (1 - p) * (1 / p) + 1 / q = 0 := by
        rw [hq]
        field_simp
        ring
      refine le_of_eq ?_
      rw [hg]
      simp only
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc,
        ← ENNReal.rpow_add _ _ hz0 hzt.ne, e1, ENNReal.rpow_zero, mul_one]
    have h1 : ∫⁻ z, f a z ∂ν ≤ (∫⁻ z, g a z ∂ν) ^ (1 / p) * (∫⁻ z, w z ∂ν) ^ (1 / q) := by
      refine (lintegral_mono_ae hle).trans ?_
      have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
        (f := fun z => g a z ^ (1 / p)) (g := fun z => w z ^ (1 / q))
        ((hga a).pow_const _).aemeasurable (hwm.pow_const _).aemeasurable
      simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one] using h2
    refine (ENNReal.rpow_le_rpow h1 hp0.le).trans (le_of_eq ?_)
    have e2 : 1 / q * p = p - 1 := by
      rw [hq]
      field_simp
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, e2]
  have hI : ∫⁻ a, ∫⁻ z, g a z ∂ν ∂μ ≤ ∫⁻ z, w z ∂ν := by
    rw [lintegral_lintegral_swap hgm.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hwfin] with z hzt
    have h1 : ∫⁻ a, g a z ∂μ = w z ^ p * w z ^ (1 - p) := by
      rw [hwp, hg]
      exact lintegral_mul_const _ ((hfz z).pow_const p)
    rw [h1]
    by_cases hz0 : w z = 0
    · rw [hz0, ENNReal.zero_rpow_of_pos hp0, zero_mul]
    rw [← ENNReal.rpow_add _ _ hz0 hzt.ne, show p + (1 - p) = 1 by ring, ENNReal.rpow_one]
  refine (lintegral_mono_ae hH).trans ?_
  have hgi : Measurable fun a => ∫⁻ z, g a z ∂ν := by
    exact hgm.lintegral_prod_right'
  rw [lintegral_mul_const _ hgi]
  refine (mul_le_mul_left hI _).trans (le_of_eq ?_)
  conv_lhs => enter [1]; rw [← ENNReal.rpow_one (∫⁻ z, w z ∂ν)]
  rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith),
    show 1 + (p - 1) = p by ring]

/-- **Minkowski's integral inequality** for functions with values in `[0, ∞]`. -/
theorem lintegral_Lp_lintegral_le {f : Ω → Z → ℝ≥0∞}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, (∫⁻ z, f a z ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ z, (∫⁻ a, f a z ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- reduction to a measurable function
  obtain ⟨g, hg, hfg⟩ := hf
  have hae : ∀ᵐ a ∂μ, ∀ᵐ z ∂ν, f a z = g (a, z) := Measure.ae_ae_of_ae_prod hfg
  have hae' : ∀ᵐ z ∂ν, ∀ᵐ a ∂μ, f a z = g (a, z) := by
    have h1 : ∀ᵐ y ∂(ν.prod μ), Function.uncurry f y.swap = g y.swap :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
    exact Measure.ae_ae_of_ae_prod h1
  have e1 : ∫⁻ a, (∫⁻ z, f a z ∂ν) ^ p ∂μ = ∫⁻ a, (∫⁻ z, g (a, z) ∂ν) ^ p ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with a ha
    rw [lintegral_congr_ae ha]
  have e2 : ∫⁻ z, (∫⁻ a, f a z ^ p ∂μ) ^ (1 / p) ∂ν =
      ∫⁻ z, (∫⁻ a, g (a, z) ^ p ∂μ) ^ (1 / p) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae'] with z hz
    refine congrArg (· ^ (1 / p)) (lintegral_congr_ae ?_)
    filter_upwards [hz] with a ha
    rw [ha]
  rw [e1, e2]
  set h : Ω → Z → ℝ≥0∞ := fun a z => g (a, z) with hh
  have hhm : Measurable (Function.uncurry h) := hg
  change (∫⁻ a, (∫⁻ z, h a z ∂ν) ^ p ∂μ) ^ (1 / p) ≤
    ∫⁻ z, (∫⁻ a, h a z ^ p ∂μ) ^ (1 / p) ∂ν
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap hhm.aemeasurable).le
  by_cases hW : ∫⁻ z, (∫⁻ a, h a z ^ p ∂μ) ^ (1 / p) ∂ν = ∞
  · rw [hW]; exact le_top
  refine (ENNReal.rpow_le_rpow (lintegral_rpow_lintegral_le hhm hp1 rfl hW)
    (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The `L^p` norm of a function bounded by an integral is at most the integral of the norms. -/
theorem eLpNorm_le_lintegral_of_enorm_le {E : Type*} [NormedAddCommGroup E] {G : Ω → E}
    (hG : AEStronglyMeasurable G μ) {f : Ω → Z → ℝ≥0∞}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν))
    (hle : ∀ᵐ a ∂μ, ‖G a‖ₑ ≤ ∫⁻ z, f a z ∂ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {B : Z → ℝ≥0∞} (hB : ∀ᵐ z ∂ν, (∫⁻ a, f a z ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ B z) :
    eLpNorm G p μ ≤ ∫⁻ z, B z ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp' hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hG]
  refine le_trans ?_ ((lintegral_Lp_lintegral_le hf hpr).trans (lintegral_mono_ae hB))
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [hle] with a ha
  exact ENNReal.rpow_le_rpow ha (zero_le_one.trans hpr)

omit [SFinite μ] in
/-- `(∫ ‖F‖ₑ^p)^{1/p} ≤ eLpNorm F p`: the right side is `∞` if `F` is not measurable. -/
theorem lintegral_enorm_rpow_le_eLpNorm {E : Type*} [NormedAddCommGroup E] (F : Ω → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    (∫⁻ a, ‖F a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ eLpNorm F p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hF : AEStronglyMeasurable F μ
  · exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hF).ge
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top

/-- **Minkowski's integral inequality**:
`‖∫ F(·, z) ν(dz)‖_{L^p(μ)} ≤ ∫ ‖F(·, z)‖_{L^p(μ)} ν(dz)`. -/
theorem eLpNorm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Ω → Z → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) :
    eLpNorm (fun a => ∫ z, F a z ∂ν) p μ ≤ ∫⁻ z, eLpNorm (fun a => F a z) p μ ∂ν := by
  have hm : AEStronglyMeasurable (fun a => ∫ z, F a z ∂ν) μ := hF.integral_prod_right'
  exact eLpNorm_le_lintegral_of_enorm_le hm (f := fun a z => ‖F a z‖ₑ) hF.enorm
    (ae_of_all _ fun a => enorm_integral_le_lintegral_enorm _) hp hp'
    (ae_of_all _ fun z => lintegral_enorm_rpow_le_eLpNorm (fun a => F a z) hp hp')

end HDHC.Plane.P8
