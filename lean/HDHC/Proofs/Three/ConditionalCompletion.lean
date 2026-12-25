module

public import HDHC.Statements.Three.ConditionalCompletion
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Proof of `ConditionalCompletion`

The law of the pair is the integral of `κ y ⊗ κ y` against the law of `Y`, where `κ` is the regular
conditional law of the point given `Y`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace H5

/-- The mean square of the difference of two independent copies is twice the variance. -/
theorem lintegral_sub_sq_prod {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ)
    (hF : MemLp F 2 μ) :
    ∫⁻ p, ENNReal.ofReal ((F p.1 - F p.2) ^ 2) ∂μ.prod μ =
      ENNReal.ofReal (2 * (∫ x, F x ^ 2 ∂μ - (∫ x, F x ∂μ) ^ 2)) := by
  have h1 : Integrable (fun p : Ω × Ω => F p.1) (μ.prod μ) :=
    (hF.integrable one_le_two).comp_fst μ
  have h2 : Integrable (fun p : Ω × Ω => F p.2) (μ.prod μ) :=
    (hF.integrable one_le_two).comp_snd μ
  have s1 : Integrable (fun p : Ω × Ω => F p.1 ^ 2) (μ.prod μ) := hF.integrable_sq.comp_fst μ
  have s2 : Integrable (fun p : Ω × Ω => F p.2 ^ 2) (μ.prod μ) := hF.integrable_sq.comp_snd μ
  have s3 : Integrable (fun p : Ω × Ω => F p.1 * F p.2) (μ.prod μ) :=
    (hF.integrable one_le_two).mul_prod (hF.integrable one_le_two)
  have e : (fun p : Ω × Ω => (F p.1 - F p.2) ^ 2) =
      fun p => F p.1 ^ 2 + F p.2 ^ 2 - 2 * (F p.1 * F p.2) := by
    funext p; ring
  have hi : Integrable (fun p : Ω × Ω => (F p.1 - F p.2) ^ 2) (μ.prod μ) := by
    rw [e]; exact (s1.add s2).sub (s3.const_mul 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  rw [e]
  have a1 : ∫ p : Ω × Ω, F p.1 ^ 2 ∂μ.prod μ = ∫ x, F x ^ 2 ∂μ := by
    have := integral_fun_fst (μ := μ) (ν := μ) (fun x => F x ^ 2)
    simpa using this
  have a2 : ∫ p : Ω × Ω, F p.2 ^ 2 ∂μ.prod μ = ∫ x, F x ^ 2 ∂μ := by
    have := integral_fun_snd (μ := μ) (ν := μ) (fun x => F x ^ 2)
    simpa using this
  have a3 : ∫ p : Ω × Ω, F p.1 * F p.2 ∂μ.prod μ = (∫ x, F x ∂μ) * ∫ x, F x ∂μ :=
    integral_prod_mul F F
  have b1 := integral_sub (s1.add s2) (s3.const_mul 2)
  have b2 := integral_add s1 s2
  simp only [Pi.add_apply] at b1 b2
  rw [b1, b2, integral_const_mul, a1, a2, a3]
  ring

end H5

open H5 in
theorem ConditionalCompletion.proof : ConditionalCompletion.Stmt := by
  intro Ω Ω' _ _ _ _ Q _ Y hY
  have : Nonempty Ω := Q.nonempty_of_neZero
  set κ := condDistrib (id : Ω → Ω) Y Q with hκ
  set QY := Q.map Y with hQY
  have : IsProbabilityMeasure QY :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hid : Measurable fun a : Ω => (Y a, a) := hY.prodMk measurable_id
  have h0 : QY ⊗ₘ κ = Q.map fun a => (Y a, a) :=
    compProd_map_condDistrib hY.aemeasurable aemeasurable_id
  have h1 : QY.bind κ = Q := by
    have h := congrArg Measure.snd h0
    rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd
      hid] at h
    exact h.trans Measure.map_id
  have hY1 : ∀ᵐ y ∂QY, ∀ᵐ ω ∂κ y, Y ω = y := by
    refine Measure.ae_ae_of_ae_compProd (p := fun q : Ω' × Ω => Y q.2 = q.1) ?_
    have hms : MeasurableSet {q : Ω' × Ω | Y q.2 = q.1} :=
      measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst
    rw [h0, ae_map_iff hid.aemeasurable hms]
    exact Filter.Eventually.of_forall fun _ => rfl
  have hbind : ∀ g : Ω × Ω → ℝ≥0∞, Measurable g → ∫⁻ p, g p ∂QY.bind (κ ×ₖ κ) =
      ∫⁻ y, ∫⁻ p, g p ∂(κ y).prod (κ y) ∂QY := fun g hg => by
    rw [Measure.lintegral_bind (κ ×ₖ κ).aemeasurable hg.aemeasurable]
    simp only [Kernel.prod_apply]
  refine ⟨QY.bind (κ ×ₖ κ), ?_, ?_, ?_, ?_⟩
  · ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.bind_apply (measurable_fst hs)
      (κ ×ₖ κ).aemeasurable, ← h1, Measure.bind_apply hs κ.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [Kernel.prod_apply, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.bind_apply (measurable_snd hs)
      (κ ×ₖ κ).aemeasurable, ← h1, Measure.bind_apply hs κ.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [Kernel.prod_apply, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  · have hm : MeasurableSet {p : Ω × Ω | Y p.1 = Y p.2} :=
      measurableSet_eq_fun (hY.comp measurable_fst) (hY.comp measurable_snd)
    change (QY.bind (κ ×ₖ κ)) {p : Ω × Ω | Y p.1 = Y p.2}ᶜ = 0
    rw [Measure.bind_apply hm.compl (κ ×ₖ κ).aemeasurable, lintegral_eq_zero_iff
      ((κ ×ₖ κ).measurable_coe hm.compl)]
    filter_upwards [hY1] with y hy
    rw [Kernel.prod_apply]
    have a1 := Measure.quasiMeasurePreserving_fst (μ := κ y) (ν := κ y) |>.ae hy
    have a2 := Measure.quasiMeasurePreserving_snd (μ := κ y) (ν := κ y) |>.ae hy
    have : ∀ᵐ p ∂(κ y).prod (κ y), Y p.1 = Y p.2 := by
      filter_upwards [a1, a2] with p h1 h2 using h1.trans h2.symm
    exact ae_iff.1 this
  · intro F hF hF2
    have hsqQ : Integrable (fun x => F x ^ 2) Q := hF2.integrable_sq
    have hsqc : Integrable (fun q : Ω' × Ω => F q.2 ^ 2) (QY ⊗ₘ κ) := by
      rw [h0]
      have hm2 : Measurable fun q : Ω' × Ω => F q.2 ^ 2 := (hF.comp measurable_snd).pow_const 2
      exact (integrable_map_measure hm2.aestronglyMeasurable hid.aemeasurable).2 hsqQ
    have hsqy : ∀ᵐ y ∂QY, Integrable (fun x => F x ^ 2) (κ y) :=
      ((Measure.integrable_compProd_iff hsqc.1).1 hsqc).1
    have hmem : ∀ᵐ y ∂QY, MemLp F 2 (κ y) := by
      filter_upwards [hsqy] with y hy
      exact (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hy
    have hI : Integrable (fun y => ∫ x, F x ^ 2 ∂κ y) QY := by
      simpa using ((Measure.integrable_compProd_iff hsqc.1).1 hsqc).2
    have hIe : ∫ y, ∫ x, F x ^ 2 ∂κ y ∂QY = ∫ x, F x ^ 2 ∂Q := by
      have hm2 : Measurable fun q : Ω' × Ω => F q.2 ^ 2 := (hF.comp measurable_snd).pow_const 2
      have := Measure.integral_compProd hsqc
      rw [h0, integral_map hid.aemeasurable hm2.aestronglyMeasurable] at this
      exact this.symm
    set G : Ω' → ℝ := fun y => ∫ x, F x ∂κ y with hG
    have hGm : StronglyMeasurable G := hF.stronglyMeasurable.integral_kernel
    have hce : Q[F | MeasurableSpace.comap Y inferInstance] =ᵐ[Q] fun a => G (Y a) :=
      condExp_ae_eq_integral_condDistrib_id hY (hF2.integrable one_le_two)
    have hce2 : MemLp (Q[F | MeasurableSpace.comap Y inferInstance]) 2 Q :=
      hF2.condExp one_le_two
    have hGY : MemLp (fun a => G (Y a)) 2 Q := (memLp_congr_ae hce).1 hce2
    have hG2 : Integrable (fun y => G y ^ 2) QY :=
      (integrable_map_measure (hGm.measurable.pow_const 2).aestronglyMeasurable
        hY.aemeasurable).2 hGY.integrable_sq
    have hG2e : ∫ y, G y ^ 2 ∂QY = ∫ a, G (Y a) ^ 2 ∂Q :=
      integral_map hY.aemeasurable (hGm.measurable.pow_const 2).aestronglyMeasurable
    have key : ∫⁻ x, ENNReal.ofReal ((F x.1 - F x.2) ^ 2) ∂QY.bind (κ ×ₖ κ) =
        ENNReal.ofReal (2 * (∫ x, F x ^ 2 ∂Q - ∫ a, G (Y a) ^ 2 ∂Q)) := by
      have hm3 : Measurable fun x : Ω × Ω => ENNReal.ofReal ((F x.1 - F x.2) ^ 2) :=
        (((hF.comp measurable_fst).sub (hF.comp measurable_snd)).pow_const 2).ennreal_ofReal
      rw [hbind _ hm3]
      have : ∫⁻ y, ∫⁻ p, ENNReal.ofReal ((F p.1 - F p.2) ^ 2) ∂(κ y).prod (κ y) ∂QY =
          ∫⁻ y, ENNReal.ofReal (2 * (∫ x, F x ^ 2 ∂κ y - G y ^ 2)) ∂QY := by
        refine lintegral_congr_ae ?_
        filter_upwards [hmem] with y hy using lintegral_sub_sq_prod _ F hy
      have hint : Integrable (fun y => 2 * (∫ x, F x ^ 2 ∂κ y - G y ^ 2)) QY :=
        (hI.sub hG2).const_mul 2
      rw [this, ← ofReal_integral_eq_lintegral_ofReal hint]
      · rw [integral_const_mul, integral_sub hI hG2, hIe, hG2e]
      · filter_upwards [hmem] with y hy
        have := variance_nonneg F (κ y)
        rw [variance_eq_sub hy] at this
        have h' : 0 ≤ ∫ x, F x ^ 2 ∂κ y - G y ^ 2 := by simpa using this
        show (0 : ℝ) ≤ 2 * (∫ x, F x ^ 2 ∂κ y - G y ^ 2)
        linarith
    rw [key, ← hF2.ofReal_variance_eq, ← hce2.ofReal_variance_eq, variance_eq_sub hF2,
      variance_eq_sub hce2, integral_condExp hY.comap_le]
    have e2 : ∫ a, (Q[F | MeasurableSpace.comap Y inferInstance]) a ^ 2 ∂Q =
        ∫ a, G (Y a) ^ 2 ∂Q := by
      refine integral_congr_ae ?_
      filter_upwards [hce] with a ha
      simp only [ha]
    have n1 : 0 ≤ ∫ a, G (Y a) ^ 2 ∂Q - (∫ x, F x ∂Q) ^ 2 := by
      have := variance_nonneg (Q[F | MeasurableSpace.comap Y inferInstance]) Q
      rw [variance_eq_sub hce2, integral_condExp hY.comap_le] at this
      simp only [Pi.pow_apply] at this
      rwa [e2] at this
    have n2 : 0 ≤ ∫ x, F x ^ 2 ∂Q - ∫ a, G (Y a) ^ 2 ∂Q := by
      rw [← hIe, ← hG2e, ← integral_sub hI hG2]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hmem] with y hy
      have := variance_nonneg F (κ y)
      rw [variance_eq_sub hy] at this
      simpa using this
    simp only [Pi.pow_apply]
    rw [e2]
    have : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [this, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add n1 (by linarith)]
    congr 1
    ring

end HDHC
