import HDHCPlane.Proofs.Kernel.HeatPotential.Derivatives
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# `f * g_t → f` in `L²_loc` as `t ↓ 0`

Shared helper for the kernel statements, used. It is not part of `HeatPotential.Stmt`. For `f ∈
L²_loc` of moderate growth the convolution is split into the part of `f` near a bounded set `E`,
where continuity of translations in `L²` applies, and the far part, which tends to zero uniformly on
`E`.

Main results: `tendsto_integral_sub_heat_sq`, `tendsto_intNorm_sub_heat`,
`tendsto_eLpNorm_heat_sub`, and for potentials with `HasGrowth`, `tendsto_intNorm_valAt_sub_heat`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ t : ℝ} {u v : Vec 2 → ℝ}

/-- `‖v(· - z) - v‖₂²` is continuous in `z`, bounded, and vanishes at `z = 0`. -/
theorem continuous_translation_sq (hv : MemLp v 2) :
    ∃ ω : Vec 2 → ℝ, Continuous ω ∧ ω 0 = 0 ∧ (∃ M : ℝ, ∀ z, |ω z| ≤ M) ∧
      ∀ z, Integrable (fun x => (v (x - z) - v x) ^ 2) ∧ ∫ x, (v (x - z) - v x) ^ 2 = ω z := by
  set V : Lp ℝ 2 (volume : Measure (Vec 2)) := hv.toLp v with hV
  set g : Vec 2 → C(Vec 2, Vec 2) := fun z => ⟨fun x => x - z, by fun_prop⟩ with hg
  have hgc : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry g ?_
    change Continuous fun p : Vec 2 × Vec 2 => p.2 - p.1
    fun_prop
  have hmp (z : Vec 2) : MeasurePreserving (g z) volume volume :=
    measurePreserving_sub_right volume z
  set T : Vec 2 → Lp ℝ 2 (volume : Measure (Vec 2)) :=
    fun z => Lp.compMeasurePreserving (g z) (hmp z) V with hT
  have hTc : Continuous T :=
    Continuous.compMeasurePreservingLp continuous_const hgc hmp ENNReal.ofNat_ne_top
  have hae (z : Vec 2) : ((T z - V : Lp ℝ 2 (volume : Measure (Vec 2))) : Vec 2 → ℝ)
      =ᵐ[volume] fun x => v (x - z) - v x := by
    have h1 := Lp.coeFn_compMeasurePreserving V (hmp z)
    have h2 : (V : Vec 2 → ℝ) =ᵐ[volume] v := hv.coeFn_toLp
    have h3 := (hmp z).quasiMeasurePreserving.ae_eq_comp h2
    filter_upwards [Lp.coeFn_sub (T z) V, h1, h2, h3] with x hx hx1 hx2 hx3
    rw [hx, Pi.sub_apply, hx2]
    change (Lp.compMeasurePreserving (g z) (hmp z) V) x - v x = _
    rw [hx1, hx3]
    rfl
  have hint (z : Vec 2) : Integrable (fun x => (v (x - z) - v x) ^ 2) :=
    ((hv.comp_measurePreserving (hmp z)).sub hv).integrable_sq
  have hsq (z : Vec 2) : ∫ x, (v (x - z) - v x) ^ 2 = ‖T z - V‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae z] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨fun z => ‖T z - V‖ ^ 2, (hTc.sub continuous_const).norm.pow 2, ?_,
    ⟨(2 * ‖V‖) ^ 2, fun z => ?_⟩, fun z => ⟨hint z, hsq z⟩⟩
  · dsimp only
    rw [← hsq]
    simp
  · rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have : ‖T z‖ = ‖V‖ := Lp.norm_compMeasurePreserving V (hmp z)
    rw [this, two_mul]

/-- `∫ g_t ω = ∫ g_1(w) ω(√t w) dw → ω(0)`. -/
theorem tendsto_integral_gauss_mul (h : IsShape q Λ) {ω : Vec 2 → ℝ} (hω : Continuous ω)
    {M : ℝ} (hM : ∀ z, |ω z| ≤ M) :
    Tendsto (fun t => ∫ z, gauss q t z * ω z) (𝓝[>] 0) (𝓝 (ω 0)) := by
  have hg1 := integrable_gauss h one_pos
  have e : ∀ t : ℝ, 0 < t → ∫ z, gauss q t z * ω z = ∫ w, gauss q 1 w * ω (√t • w) := by
    intro t ht
    have h1 (w : Vec 2) : gauss q 1 w = t * gauss q t (√t • w) := by
      have e2 : gaugeSq q (√t • w) = t * gaugeSq q w := by
        have hs := Real.sq_sqrt ht.le
        have : gaugeSq q (√t • w) = √t ^ 2 * gaugeSq q w := by
          simp only [gaugeSq, vecNormSq_two, matVecMul, Fin.sum_univ_two, Pi.smul_apply,
            smul_eq_mul]
          ring
        rw [this, hs]
      have e3 : -(t * gaugeSq q w) / (4 * t) = -gaugeSq q w / (4 * 1) := by
        field_simp
      have := (det_pos' h).ne'
      have := Real.pi_ne_zero
      have := ht.ne'
      unfold gauss
      rw [e2, e3]
      field_simp
    have h2 := Measure.integral_comp_smul volume (fun z => gauss q t z * ω z) (√t)
    rw [Module.finrank_fin_fun, Real.sq_sqrt ht.le, abs_of_pos (inv_pos.2 ht), smul_eq_mul] at h2
    simp_rw [h1, mul_assoc]
    rw [integral_const_mul, h2, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have lim : Tendsto (fun t => ∫ w, gauss q 1 w * ω (√t • w)) (𝓝[>] 0)
      (𝓝 (∫ w, gauss q 1 w * ω 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => gauss q 1 w * M)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun w => ?_)
      (hg1.mul_const M) (ae_of_all _ fun w => ?_)
    · exact ((continuous_gauss q 1).mul (hω.comp (continuous_const_smul _))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (gauss_nonneg h one_pos w)]
      exact mul_le_mul_of_nonneg_left (hM _) (gauss_nonneg h one_pos w)
    · have h0 : Tendsto (fun t : ℝ => √t • w) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => √t • w) (𝓝 0) (𝓝 (√0 • w)) :=
          (Real.continuous_sqrt.tendsto 0).smul_const w
        rw [Real.sqrt_zero, zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact ((hω.tendsto 0).comp h0).const_mul _
  rw [integral_mul_const, integral_gauss h one_pos, one_mul] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (e t ht).symm

/-- Jensen for the probability density `g_t`. -/
theorem sq_integral_gauss_mul_le (h : IsShape q Λ) (ht : 0 < t) {w : Vec 2 → ℝ}
    (hwm : AEStronglyMeasurable w volume) (h2 : Integrable fun z => gauss q t z * w z ^ 2) :
    (∫ z, gauss q t z * w z) ^ 2 ≤ ∫ z, gauss q t z * w z ^ 2 := by
  have hg := integrable_gauss h ht
  have h1 : Integrable fun z => gauss q t z * w z := by
    refine ((hg.add h2).div_const 2).mono'
      ((continuous_gauss q t).aestronglyMeasurable.mul hwm) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gauss_nonneg h ht z), Real.norm_eq_abs, Pi.add_apply]
    have : |w z| ≤ (1 + w z ^ 2) / 2 := by
      nlinarith [sq_nonneg (|w z| - 1), sq_abs (w z)]
    have := mul_le_mul_of_nonneg_left this (gauss_nonneg h ht z)
    linarith
  set m := ∫ z, gauss q t z * w z with hm
  have h0 : 0 ≤ ∫ z, gauss q t z * (w z - m) ^ 2 :=
    integral_nonneg fun z => mul_nonneg (gauss_nonneg h ht z) (sq_nonneg _)
  have e : (fun z => gauss q t z * (w z - m) ^ 2) =
      fun z => gauss q t z * w z ^ 2 - 2 * m * (gauss q t z * w z) + m ^ 2 * gauss q t z := by
    funext z; ring
  have e1 : Integrable fun z => gauss q t z * w z ^ 2 - 2 * m * (gauss q t z * w z) :=
    h2.sub (h1.const_mul (2 * m))
  rw [e, integral_add e1 (hg.const_mul _), integral_sub h2 (h1.const_mul _), integral_const_mul,
    integral_const_mul, integral_gauss h ht, ← hm] at h0
  nlinarith

/-- `v * g_t → v` in `L²(ℝ²)`. -/
theorem tendsto_integral_heat_sub_sq (h : IsShape q Λ) (hvm : StronglyMeasurable v)
    (hv : MemLp v 2) (hmod : Moderate v) :
    ∃ D : ℝ → ℝ, Tendsto D (𝓝[>] 0) (𝓝 0) ∧ ∀ t : ℝ, 0 < t →
      ∃ F : Vec 2 → ℝ, Integrable F ∧ (∀ x, (heat q t v x - v x) ^ 2 ≤ F x) ∧ ∫ x, F x = D t := by
  obtain ⟨ω, hωc, hω0, ⟨M, hM⟩, hω⟩ := continuous_translation_sq hv
  refine ⟨fun t => ∫ z, gauss q t z * ω z,
    by simpa only [hω0] using tendsto_integral_gauss_mul h hωc hM, fun t ht => ?_⟩
  have hd := det_pos' h
  set H : Vec 2 → Vec 2 → ℝ := fun x z => gauss q t z * (v (x - z) - v x) ^ 2 with hH
  have hHm : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
    have h1 : StronglyMeasurable fun p : Vec 2 × Vec 2 => v (p.1 - p.2) :=
      hvm.comp_measurable (measurable_fst.sub measurable_snd)
    have h2 : StronglyMeasurable fun p : Vec 2 × Vec 2 => v p.1 :=
      hvm.comp_measurable measurable_fst
    have h3 : StronglyMeasurable fun p : Vec 2 × Vec 2 => gauss q t p.2 :=
      ((continuous_gauss q t).comp continuous_snd).stronglyMeasurable
    exact (h3.mul ((h1.sub h2).pow 2)).aestronglyMeasurable
  have hnorm (z : Vec 2) : ∫ x, ‖H x z‖ = gauss q t z * ω z := by
    have e : (fun x => ‖H x z‖) = fun x => gauss q t z * (v (x - z) - v x) ^ 2 :=
      funext fun x => Real.norm_of_nonneg (mul_nonneg (gauss_nonneg h ht z) (sq_nonneg _))
    rw [e, integral_const_mul, (hω z).2]
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [integrable_prod_iff' hHm]
    refine ⟨ae_of_all _ fun z => (hω z).1.const_mul (gauss q t z), ?_⟩
    have : Integrable fun z => gauss q t z * ω z :=
      (integrable_gauss h ht).mul_bdd (c := M) hωc.aestronglyMeasurable (ae_of_all _ fun z => hM z)
    exact this.congr (ae_of_all _ fun z => (hnorm z).symm)
  refine ⟨fun x => ∫ z, H x z, hint.integral_prod_left, fun x => ?_, ?_⟩
  · have hw : Integrable fun z => gauss q t z * (v (x - z) - v x) ^ 2 := by
      have h1 : MemLp (fun z => v (x - z)) 2 :=
        hv.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      set K : ℝ := (4 * Real.pi * t * q.det)⁻¹ with hK
      have hgK (z : Vec 2) : gauss q t z ≤ K := by
        refine mul_le_of_le_one_right (inv_nonneg.2 (by positivity))
          (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (gaugeSq_nonneg _ _)) (by positivity)
      have hm : AEStronglyMeasurable (fun z => gauss q t z * (v (x - z) - v x) ^ 2) volume :=
        (continuous_gauss q t).aestronglyMeasurable.mul
          ((h1.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
      refine ((h1.integrable_sq.const_mul (2 * K)).add
        ((integrable_gauss h ht).const_mul (2 * v x ^ 2))).mono' hm (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg h ht z) (sq_nonneg _)), Pi.add_apply]
      have h3 : (v (x - z) - v x) ^ 2 ≤ 2 * v (x - z) ^ 2 + 2 * v x ^ 2 := by
        nlinarith [sq_nonneg (v (x - z) + v x)]
      have h4 := mul_le_mul_of_nonneg_left h3 (gauss_nonneg h ht z)
      have h5 := mul_le_mul_of_nonneg_right (hgK z) (sq_nonneg (v (x - z)))
      nlinarith
    have hrep : heat q t v x - v x = ∫ z, gauss q t z * (v (x - z) - v x) := by
      have h1 : heat q t v x = ∫ z, gauss q t z * v (x - z) := by
        rw [heat, ← integral_sub_left_eq_self (fun z => gauss q t (x - z) * v z) volume x]
        simp only [sub_sub_cancel]
      have h2 : Integrable fun z => gauss q t z * v (x - z) := by
        have := (integrable_gauss_mul h hmod ht x).comp_sub_left x
        simpa only [sub_sub_cancel] using this
      simp_rw [mul_sub]
      rw [integral_sub h2 ((integrable_gauss h ht).mul_const _), integral_mul_const,
        integral_gauss h ht, one_mul, h1]
    rw [hrep]
    exact sq_integral_gauss_mul_le h ht (w := fun z => v (x - z) - v x)
      ((hvm.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable.sub
        aestronglyMeasurable_const) hw
  · rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [hH]
    dsimp only
    rw [integral_const_mul, (hω z).2]

theorem continuous_heat (h : IsShape q Λ) (hu : Moderate u) (ht : 0 < t) :
    Continuous (heat q t u) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_heat h hu ht x).continuousAt

/-- `u * g_t` is square integrable on bounded sets. -/
theorem memLp_heat_restrict (h : IsShape q Λ) (hu : Moderate u) (ht : 0 < t) {E : Set (Vec 2)}
    (hE : Bornology.IsBounded E) : MemLp (heat q t u) 2 (volume.restrict E) := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : Vec 2)
  have hK := isCompact_closedBall (0 : Vec 2) R
  have hfin : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Vec 2) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hc := continuous_heat h hu ht
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have : MemLp (heat q t u) 2 (volume.restrict (Metric.closedBall (0 : Vec 2) R)) :=
    MemLp.of_bound hc.aestronglyMeasurable M
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hM))
  exact this.mono_measure (Measure.restrict_mono hR le_rfl)

/-- The part of `u` far from a ball contributes `O(t)` to `u * g_t` on a smaller ball. -/
theorem abs_heat_far_le (h : IsShape q Λ) (hu : Moderate u) (R : ℝ)
    (hfar : ∀ z, ‖z‖ ≤ R + 1 → u z = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Vec 2, ‖x‖ ≤ R → |heat q t u x| ≤ K * t := by
  have hd := det_pos' h
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_lambda h)
  set c : ℝ := 1 / (8 * Λ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set a : ℝ := 1 / (16 * Λ ^ 2) with ha
  have ha0 : 0 < a := by positivity
  set M : ℝ := ∫ z, ‖u z * Real.exp (-(a * ‖z‖ ^ 2))‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  set A : ℝ := (4 * Real.pi * q.det)⁻¹ * Real.exp (R ^ 2 / (8 * Λ ^ 2)) * (2 / c ^ 2) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ (4 * Real.pi * q.det)⁻¹ := inv_nonneg.2 (by positivity)
    positivity
  refine ⟨A * M, mul_nonneg hA0 hM0, fun t ht ht1 x hx => ?_⟩
  have hexp : Real.exp (-(c / t)) ≤ 2 / c ^ 2 * t ^ 2 := by
    have h1 := Real.pow_div_factorial_le_exp (c / t) (div_nonneg hc0.le ht.le) 2
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h1).trans (le_of_eq ?_)
    norm_num
    field_simp
  have key : ∀ z, ‖gauss q t (x - z) * u z‖ ≤
      A * t * ‖u z * Real.exp (-(a * ‖z‖ ^ 2))‖ := by
    intro z
    rcases le_or_gt ‖z‖ (R + 1) with hz | hz
    · simp [hfar z hz]
    have h1 : 1 ≤ ‖x - z‖ := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      linarith
    have h2 : ‖z‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * R ^ 2 := by
      have h3 : ‖z‖ ≤ ‖x - z‖ + R := by
        have := norm_le_norm_add_norm_sub' z x
        rw [norm_sub_rev] at this
        linarith
      have h4 := pow_le_pow_left₀ (norm_nonneg z) h3 2
      nlinarith [sq_nonneg (‖x - z‖ - R)]
    set γ := gaugeSq q (x - z) with hγ
    have hγ0 : 0 ≤ γ := gaugeSq_nonneg _ _
    have h5 : ‖x - z‖ ^ 2 ≤ Λ ^ 2 * γ := norm_sq_le_gaugeSq h _
    have h6 : 1 ≤ Λ ^ 2 * γ := le_trans (one_le_pow₀ h1) h5
    have h7 : Real.exp (-γ / (4 * t)) ≤
        Real.exp (-(c / t)) * (Real.exp (R ^ 2 / (8 * Λ ^ 2)) * Real.exp (-(a * ‖z‖ ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h8 : c / t ≤ γ / (8 * t) := by
        rw [hc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 8 * t by positivity)
        nlinarith
      have h9 : γ / 8 ≤ γ / (8 * t) :=
        div_le_div_of_nonneg_left hγ0 (by positivity) (by linarith)
      have h10 : a * ‖z‖ ^ 2 ≤ γ / 8 + R ^ 2 / (8 * Λ ^ 2) := by
        rw [ha, show γ / 8 + R ^ 2 / (8 * Λ ^ 2) = (2 * (Λ ^ 2 * γ) + 2 * R ^ 2) / (16 * Λ ^ 2) by
          field_simp; ring, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h11 : -γ / (4 * t) = -(γ / (8 * t)) + -(γ / (8 * t)) := by field_simp; ring
      linarith
    have h12 : gauss q t (x - z) ≤ A * t * Real.exp (-(a * ‖z‖ ^ 2)) := by
      have e : (4 * Real.pi * t * q.det)⁻¹ = (4 * Real.pi * q.det)⁻¹ * t⁻¹ := by
        rw [← mul_inv]; ring_nf
      have hi : 0 ≤ (4 * Real.pi * t * q.det)⁻¹ := inv_nonneg.2 (by positivity)
      rw [gauss, ← hγ]
      refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_right hexp
        (by positivity))) hi).trans (le_of_eq ?_)
      rw [e, hA]
      have := ht.ne'
      field_simp
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (gauss_nonneg h ht _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right h12 (norm_nonneg _)).trans (le_of_eq (by ring))
  have hI := integrable_gauss_mul h hu ht x
  rw [heat, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hu.2 a ha0).norm.const_mul (A * t))
    (ae_of_all _ key)).trans (le_of_eq ?_)
  rw [integral_const_mul, ← hM]
  ring

/-- `f * g_t → f` in `L²(E)` for bounded `E`: the integral form. -/
theorem tendsto_integral_sub_heat_sq (h : IsShape q Λ)
    (hu : ∀ K : Set (Vec 2), IsCompact K → MemLp u 2 (volume.restrict K)) (hmod : Moderate u)
    {E : Set (Vec 2)} (hE : Bornology.IsBounded E) :
    Tendsto (fun t => ∫ x in E, (u x - heat q t u x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hE.subset_closedBall (0 : Vec 2)
  set R := |R₀| with hRdef
  have hR : 0 ≤ R := abs_nonneg _
  have hER : E ⊆ Metric.closedBall (0 : Vec 2) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_abs_self _))
  set B := Metric.closedBall (0 : Vec 2) (R + 1) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  set u' := hmod.1.mk u with hu'
  have huu : u =ᵐ[volume] u' := hmod.1.ae_eq_mk
  set v := B.indicator u' with hv
  set w := Bᶜ.indicator u' with hw
  have hvm : StronglyMeasurable v := hmod.1.stronglyMeasurable_mk.indicator hBm
  have hwm : StronglyMeasurable w := hmod.1.stronglyMeasurable_mk.indicator hBm.compl
  have hvL : MemLp v 2 := by
    rw [hv, memLp_indicator_iff_restrict hBm]
    exact (hu B (isCompact_closedBall _ _)).ae_eq (ae_restrict_of_ae huu)
  have hmodv (s : Set (Vec 2)) (hs : MeasurableSet s) : Moderate (s.indicator u') := by
    refine ⟨(hmod.1.stronglyMeasurable_mk.indicator hs).aestronglyMeasurable, fun a ha => ?_⟩
    have h1 : Integrable fun z => u' z * Real.exp (-(a * ‖z‖ ^ 2)) :=
      (hmod.2 a ha).congr (huu.mono fun z hz => by dsimp only; rw [hz])
    have e : (fun z => s.indicator u' z * Real.exp (-(a * ‖z‖ ^ 2))) =
        s.indicator fun z => u' z * Real.exp (-(a * ‖z‖ ^ 2)) := by
      funext z
      by_cases hz : z ∈ s
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [e]
    exact h1.indicator hs
  have hmv : Moderate v := hmodv B hBm
  have hmw : Moderate w := hmodv Bᶜ hBm.compl
  have hsplit (t : ℝ) (ht : 0 < t) (x : Vec 2) : heat q t u x = heat q t v x + heat q t w x := by
    have e : heat q t u x = ∫ z, gauss q t (x - z) * u' z :=
      integral_congr_ae (huu.mono fun z hz => by dsimp only; rw [hz])
    rw [e, heat, heat, ← integral_add (integrable_gauss_mul h hmv ht x)
      (integrable_gauss_mul h hmw ht x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← mul_add, hv, hw, indicator_self_add_compl_apply]
  obtain ⟨K, hK, hfar⟩ := abs_heat_far_le h hmw R fun z hz => by
    rw [hw, indicator_of_notMem]
    rw [mem_compl_iff, not_not, hB, mem_closedBall_zero_iff]
    exact hz
  obtain ⟨D, hD, hDF⟩ := tendsto_integral_heat_sub_sq h hvm hvL hmv
  have hfinE : IsFiniteMeasure (volume.restrict E) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hE.measure_lt_top⟩
  have lim : Tendsto (fun t => 2 * D t + 2 * (K * t) ^ 2 * volume.real E) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * (K * t) ^ 2 * volume.real E) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => 2 * (K * t) ^ 2 * volume.real E) (𝓝 0)
          (𝓝 (2 * (K * 0) ^ 2 * volume.real E)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (hD.const_mul 2).add h1
  refine squeeze_zero' (Eventually.of_forall fun t => integral_nonneg fun _ => sq_nonneg _) ?_ lim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  obtain ⟨F, hF, hle, hFi⟩ := hDF t ht.1
  have hFn (x : Vec 2) : 0 ≤ F x := (sq_nonneg _).trans (hle x)
  have hae : ∀ᵐ x ∂(volume.restrict E),
      (u x - heat q t u x) ^ 2 ≤ 2 * F x + 2 * (K * t) ^ 2 := by
    have h1 : ∀ᵐ x ∂(volume.restrict E), x ∈ Metric.closedBall (0 : Vec 2) R :=
      (ae_restrict_of_ae_restrict_of_subset hER (ae_restrict_mem measurableSet_closedBall))
    filter_upwards [h1, ae_restrict_of_ae huu] with x hx hux
    rw [mem_closedBall_zero_iff] at hx
    have hvx : v x = u x := by
      rw [hv, indicator_of_mem, hux]
      rw [hB, mem_closedBall_zero_iff]
      linarith
    have h2 := hfar t ht.1 ht.2.le x hx
    have h3 : heat q t w x ^ 2 ≤ (K * t) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 := hle x
    rw [hvx] at h4
    rw [hsplit t ht.1 x]
    nlinarith [sq_nonneg (heat q t v x - u x - heat q t w x)]
  have hi : Integrable (fun x => 2 * F x + 2 * (K * t) ^ 2) (volume.restrict E) :=
    (hF.integrableOn.const_mul 2).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi hae).trans ?_
  rw [integral_add (hF.integrableOn.const_mul 2) (integrable_const _), integral_const_mul,
    setIntegral_const, smul_eq_mul, mul_comm (volume.real E), ← hFi]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hF (ae_of_all _ hFn)) zero_le_two) le_rfl

/-- `‖f - f * g_t‖_{L²(E)} → 0`. -/
theorem tendsto_intNorm_sub_heat (h : IsShape q Λ)
    (hu : ∀ K : Set (Vec 2), IsCompact K → MemLp u 2 (volume.restrict K)) (hmod : Moderate u)
    {E : Set (Vec 2)} (hE : Bornology.IsBounded E) :
    Tendsto (fun t => intNorm E fun x => u x - heat q t u x) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_integral_sub_heat_sq h hu hmod hE).sqrt
  rwa [Real.sqrt_zero] at this

/-- `f * g_t → f` in `L²(E)`, as an `eLpNorm`. -/
theorem tendsto_eLpNorm_heat_sub (h : IsShape q Λ)
    (hu : ∀ K : Set (Vec 2), IsCompact K → MemLp u 2 (volume.restrict K)) (hmod : Moderate u)
    {E : Set (Vec 2)} (hE : Bornology.IsBounded E) :
    Tendsto (fun t => eLpNorm (fun x => heat q t u x - u x) 2 (volume.restrict E)) (𝓝[>] 0)
      (𝓝 0) := by
  have huE : MemLp u 2 (volume.restrict E) := by
    obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : Vec 2)
    exact (hu _ (isCompact_closedBall (0 : Vec 2) R)).mono_measure (Measure.restrict_mono hR le_rfl)
  have lim : Tendsto (fun t => ENNReal.ofReal
      ((∫ x in E, (u x - heat q t u x) ^ 2) ^ (2⁻¹ : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_integral_sub_heat_sq h hu hmod hE).rpow_const
      (p := (2⁻¹ : ℝ)) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hm : MemLp (fun x => heat q t u x - u x) 2 (volume.restrict E) :=
    (memLp_heat_restrict h hmod ht hE).sub huE
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 2
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    ring

/-! ## Potentials of polynomial growth -/

theorem memLp_valAt {f : Potential} (hf : HasGrowth q f) (e : Vec 2) :
    ∀ K : Set (Vec 2), IsCompact K → MemLp (f.valAt e) 2 (volume.restrict K) := fun K hK => by
  have h (i : Fin 2) : MemLp (fun x => e i * f.val i x) 2 (volume.restrict K) :=
    ((hf.isH1Loc i).memL2 K hK (subset_univ _)).const_mul (e i)
  exact memLp_finsetSum _ fun i _ => h i

theorem moderate_val {f : Potential} (h : IsShape q Λ) (hf : HasGrowth q f) (i : Fin 2) :
    Moderate (f.val i) :=
  moderate_of_growth h (fun K hK => (hf.isH1Loc i).memL2 K hK (subset_univ _)) (hf.growth i)

theorem moderate_valAt {f : Potential} (h : IsShape q Λ) (hf : HasGrowth q f) (e : Vec 2) :
    Moderate (f.valAt e) := by
  have hm (i : Fin 2) := moderate_val h hf i
  have ev : f.valAt e = fun x => ∑ i, e i * f.val i x := rfl
  rw [ev]
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hm i).1.const_mul (e i),
    fun a ha => ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => ((hm i).2 a ha).const_mul (e i)

/-- `f_e * g_t = e_1 (f_{e_1} * g_t) + e_2 (f_{e_2} * g_t)`. -/
theorem heat_valAt {f : Potential} (h : IsShape q Λ) (hf : HasGrowth q f) (ht : 0 < t)
    (e x : Vec 2) : heat q t (f.valAt e) x = ∑ i, e i * heat q t (f.val i) x := by
  have hi (i : Fin 2) : Integrable fun z => e i * (gauss q t (x - z) * f.val i z) :=
    (integrable_gauss_mul h (moderate_val h hf i) ht x).const_mul (e i)
  simp only [heat, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Potential.valAt, Finset.mul_sum, mul_left_comm]

/-- `‖f_e - f_e * g_t‖_{L²(E)} → 0`, the form used for the correctors and stream functions. -/
theorem tendsto_intNorm_valAt_sub_heat {f : Potential} (h : IsShape q Λ) (hf : HasGrowth q f)
    (e : Vec 2) {E : Set (Vec 2)} (hE : Bornology.IsBounded E) :
    Tendsto (fun t => intNorm E fun x => f.valAt e x - heat q t (f.valAt e) x) (𝓝[>] 0)
      (𝓝 0) :=
  tendsto_intNorm_sub_heat h (memLp_valAt hf e) (moderate_valAt h hf e) hE

end HDHC.Plane.P7
