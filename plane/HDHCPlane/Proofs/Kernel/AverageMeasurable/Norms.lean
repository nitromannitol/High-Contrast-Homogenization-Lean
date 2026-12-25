import HDHCPlane.Defs.Data
import HDHCPlane.Proofs.Cube.Caccioppoli.Translate

/-!
# Norms on a bounded set: limits and measurability

Helpers of `AverageMeasurable.Stmt`: `intNorm` and `oscNorm` are continuous for convergence in
`L²(E)`, do not see additive constants, and are measurable in a parameter for a jointly measurable
function.
-/

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace HDHC.Plane.P9

variable {E : Set (Vec 2)} {f g : Vec 2 → ℝ}

theorem norm_toLp_eq_intNorm (hf : MemLp f 2 (volume.restrict E)) :
    ‖hf.toLp f‖ = intNorm E f := by
  rw [intNorm, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem abs_intNorm_sub_le (hf : MemLp f 2 (volume.restrict E))
    (hg : MemLp g 2 (volume.restrict E)) :
    |intNorm E f - intNorm E g| ≤ intNorm E fun x => f x - g x := by
  have h : MemLp (fun x => f x - g x) 2 (volume.restrict E) := hf.sub hg
  rw [← norm_toLp_eq_intNorm hf, ← norm_toLp_eq_intNorm hg, ← norm_toLp_eq_intNorm h,
    show h.toLp (fun x => f x - g x) = hf.toLp f - hg.toLp g from MemLp.toLp_sub hf hg]
  exact abs_norm_sub_norm_le _ _

theorem intNorm_sub_comm (f g : Vec 2 → ℝ) :
    (intNorm E fun x => f x - g x) = intNorm E fun x => g x - f x := by
  rw [intNorm, intNorm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- `‖g - ⨍_E g‖_E` as a continuous function of the class of `g` in `L²(E)`. -/
theorem tendsto_oscNorm (hE : volume E ≠ ⊤) {F : ℕ → Vec 2 → ℝ}
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict E)) (hg : MemLp g 2 (volume.restrict E))
    (hlim : Tendsto (fun n => intNorm E fun x => F n x - g x) atTop (𝓝 0)) :
    Tendsto (fun n => oscNorm E (F n)) atTop (𝓝 (oscNorm E g)) := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  set one : Lp ℝ 2 (volume.restrict E) := (memLp_const (1 : ℝ)).toLp _ with hone
  set c : ℝ := (volume E).toReal⁻¹ with hc
  set Φ : Lp ℝ 2 (volume.restrict E) → ℝ :=
    fun G => √(c * ‖G - (c * ⟪one, G⟫) • one‖ ^ 2) with hΦ
  have hrep : ∀ (u : Vec 2 → ℝ) (hu : MemLp u 2 (volume.restrict E)),
      oscNorm E u = Φ (hu.toLp u) := by
    intro u hu
    have havg : volumeAverage E u = c * ⟪one, hu.toLp u⟫ := by
      rw [volumeAverage, ← hc, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, (memLp_const (1 : ℝ)
        (μ := volume.restrict E) (p := 2)).coeFn_toLp] with x h1 h2
      rw [h1, hone, h2]
      simp
    have hsub : MemLp (fun x => u x - volumeAverage E u) 2 (volume.restrict E) :=
      hu.sub (memLp_const _)
    have hcls : hsub.toLp _ = hu.toLp u - (c * ⟪one, hu.toLp u⟫) • one := by
      rw [← havg]
      refine Lp.ext ?_
      filter_upwards [hsub.coeFn_toLp, hu.coeFn_toLp, (memLp_const (1 : ℝ)
        (μ := volume.restrict E) (p := 2)).coeFn_toLp,
        Lp.coeFn_sub (hu.toLp u) (volumeAverage E u • one),
        Lp.coeFn_smul (volumeAverage E u) one] with x h1 h2 h3 h4 h5
      rw [h1, h4, Pi.sub_apply, h5, Pi.smul_apply, h2, hone, h3, smul_eq_mul, mul_one]
    rw [hΦ]
    change _ = √(c * ‖hu.toLp u - (c * ⟪one, hu.toLp u⟫) • one‖ ^ 2)
    rw [← hcls, norm_toLp_eq_intNorm hsub, oscNorm, l2Norm, volumeAverage, ← hc, intNorm,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hcont : Continuous Φ := by
    have h1 : Continuous fun G : Lp ℝ 2 (volume.restrict E) => ⟪one, G⟫ :=
      Continuous.inner continuous_const continuous_id
    have h2 : Continuous fun G : Lp ℝ 2 (volume.restrict E) => (c * ⟪one, G⟫) • one :=
      (continuous_const.mul h1).smul continuous_const
    have h3 : Continuous fun G : Lp ℝ 2 (volume.restrict E) => G - (c * ⟪one, G⟫) • one :=
      continuous_id.sub h2
    exact Real.continuous_sqrt.comp (continuous_const.mul (h3.norm.pow 2))
  have htend : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hlim.congr fun n => ?_
    have h : MemLp (fun x => F n x - g x) 2 (volume.restrict E) := (hF n).sub hg
    rw [← norm_toLp_eq_intNorm h,
      show h.toLp (fun x => F n x - g x) = (hF n).toLp (F n) - hg.toLp g from
        MemLp.toLp_sub (hF n) hg]
  rw [hrep g hg]
  exact ((hcont.tendsto _).comp htend).congr fun n => (hrep _ (hF n)).symm

/-- Additive constants do not change `‖g - ⨍_E g‖_E`. -/
theorem oscNorm_sub_const (hE : volume E ≠ ⊤) (hg : MemLp g 2 (volume.restrict E)) (c : ℝ) :
    (oscNorm E fun x => g x - c) = oscNorm E g := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  rcases eq_or_ne (volume E).toReal 0 with h0 | h0
  · simp [oscNorm, l2Norm, volumeAverage, h0]
  have havg : (volumeAverage E fun x => g x - c) = volumeAverage E g - c := by
    rw [volumeAverage, volumeAverage, integral_sub (hg.integrable one_le_two) (integrable_const c),
      setIntegral_const, smul_eq_mul, Measure.real, mul_sub, inv_mul_cancel_left₀ h0]
  unfold oscNorm
  rw [havg]
  congr 1
  funext x
  ring

section Measurable

variable {α : Type*} [MeasurableSpace α] {H : Vec 2 × α → ℝ}

theorem measurable_setIntegral (hH : Measurable H) (E : Set (Vec 2)) :
    Measurable fun a => ∫ x in E, H (x, a) :=
  (hH.stronglyMeasurable.integral_prod_left' (μ := volume.restrict E)).measurable

theorem measurable_volumeAverage (hH : Measurable H) (E : Set (Vec 2)) :
    Measurable fun a => volumeAverage E fun x => H (x, a) :=
  (measurable_setIntegral hH E).const_mul _

theorem measurable_intNorm (hH : Measurable H) (E : Set (Vec 2)) :
    Measurable fun a => intNorm E fun x => H (x, a) :=
  (measurable_setIntegral (hH.pow_const 2) E).sqrt

theorem measurable_oscNorm (hH : Measurable H) (E : Set (Vec 2)) :
    Measurable fun a => oscNorm E fun x => H (x, a) := by
  have h1 : Measurable fun z : Vec 2 × α => (H z - volumeAverage E fun x => H (x, z.2)) ^ 2 :=
    (hH.sub ((measurable_volumeAverage hH E).comp measurable_snd)).pow_const 2
  exact (measurable_volumeAverage h1 E).sqrt

end Measurable

/-- `‖f - ⨍_U f‖_U ≤ (|E| / |U|)^{1/2} ‖f - ⨍_E f‖_E` for `U ⊆ E`. -/
theorem oscNorm_le_of_subset {U : Set (Vec 2)} (hUE : U ⊆ E) (hE : volume E ≠ ⊤)
    (hf : MemLp f 2 (volume.restrict E)) {K : ℝ} (hK : 0 ≤ K)
    (hvol : (volume E).toReal ≤ K ^ 2 * (volume U).toReal) :
    oscNorm U f ≤ K * oscNorm E f := by
  have hU : volume U ≠ ⊤ := ne_top_of_le_ne_top hE (measure_mono hUE)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hfU : MemLp f 2 (volume.restrict U) := hf.mono_measure (Measure.restrict_mono hUE le_rfl)
  set m := volumeAverage E f with hm
  have h1 := P2.integralAverage_sq_sub_le hU hfU m
  have hint : IntegrableOn (fun x => (f x - m) ^ 2) E := (hf.sub (memLp_const m)).integrable_sq
  have h2 : ∫ x in U, (f x - m) ^ 2 ≤ ∫ x in E, (f x - m) ^ 2 :=
    setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _) hUE.eventuallyLE
  have hIE : 0 ≤ ∫ x in E, (f x - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have key : (volumeAverage U fun x => (f x - volumeAverage U f) ^ 2) ≤
      K ^ 2 * volumeAverage E fun x => (f x - m) ^ 2 := by
    refine h1.trans ?_
    rw [volumeAverage, volumeAverage]
    rcases (ENNReal.toReal_nonneg : 0 ≤ (volume U).toReal).eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]
      positivity
    have hE0 : 0 < (volume E).toReal :=
      h0.trans_le (ENNReal.toReal_mono hE (measure_mono hUE))
    have h3 : (volume U).toReal⁻¹ ≤ K ^ 2 * (volume E).toReal⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hE0, inv_mul_le_iff₀ h0, mul_comm]
      exact hvol
    calc (volume U).toReal⁻¹ * ∫ x in U, (f x - m) ^ 2
        ≤ (volume U).toReal⁻¹ * ∫ x in E, (f x - m) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 h0.le)
      _ ≤ K ^ 2 * (volume E).toReal⁻¹ * ∫ x in E, (f x - m) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 hIE
      _ = _ := by ring
  unfold oscNorm l2Norm
  rw [← hm]
  refine (Real.sqrt_le_sqrt key).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

end HDHC.Plane.P9
