module

public import HDHC.Statements.Walk.RecordProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Proof of the projection on records

The proof of `HDHC.RecordProjection`. The proof uses only that the
record and the second sample are independent and that the second sample has the law `Q`, for a
kernel that is given. No other statement is an input. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

section Abstract

variable {Ω X R : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace R]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure X} [IsProbabilityMeasure Q]
  {κ : Kernel Ω X} [IsMarkovKernel κ] {w : Ω → R}

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem lintegral_pair [SFinite μ] [IsSFiniteKernel κ] (hw : Measurable w)
    (hlaw : ((μ ⊗ₘ κ).map fun r => (w r.1, r.2)) = (μ.map w).prod Q)
    {f : R × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f (w r.1, r.2) ∂(μ ⊗ₘ κ) = ∫⁻ p, ∫⁻ x, f (w p, x) ∂Q ∂μ := by
  have h1 : Measurable fun r : Ω × X => (w r.1, r.2) := by fun_prop
  rw [← lintegral_map hf h1, hlaw, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hw]

theorem lintegral_first {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r.1 ∂(μ ⊗ₘ κ) = ∫⁻ p, f p ∂μ := by
  have h1 := lintegral_map (μ := μ ⊗ₘ κ) hf measurable_fst
  rw [← h1]
  exact congrArg (fun ρ => ∫⁻ p, f p ∂ρ) (Measure.fst_compProd μ κ)

/-- The estimate for a bounded weight. -/
theorem projection_bounded (hm : m = MeasurableSpace.comap w inferInstance) (hw : Measurable w)
    (hlaw : ((μ ⊗ₘ κ).map fun r => (w r.1, r.2)) = (μ.map w).prod Q)
    {F₀ : Ω → ℝ} (hF₀ : MemLp F₀ 2 μ) {F : X → ℝ} (hF : MemLp F 2 Q)
    {a : Ω → ℝ≥0∞} (ha : Measurable a) {b : R × X → ℝ≥0∞} (hb : Measurable b)
    {ex : Ω × X → ℝ≥0∞} (hex : Measurable ex)
    (h : ∀ᵐ r ∂(μ ⊗ₘ κ), ‖F₀ r.1 - F r.2‖ₑ ^ 2 ≤ a r.1 * b (w r.1, r.2) + ex r)
    {θ : R → ℝ} (hθ : Measurable θ) {n : ℝ} (hθn : ∀ y, 0 ≤ θ y ∧ θ y ≤ n) :
    (∫⁻ p, ENNReal.ofReal (θ (w p)) *
        ‖(μ[fun p => F₀ p - ∫ x, F x ∂Q | m]) p‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ p, ENNReal.ofReal (θ (w p)) * ((∫⁻ x, b (w p, x) ∂Q) * a p) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ r, ENNReal.ofReal (θ (w r.1)) * ex r ∂(μ ⊗ₘ κ)) ^ (1 / 2 : ℝ) := by
  have hmle := hm.le.trans hw.comap_le
  set e : ℝ := ∫ x, F x ∂Q with he
  set H : Ω → ℝ := fun p => F₀ p - e with hH
  have hHL : MemLp H 2 μ := hF₀.sub (memLp_const e)
  set G : Ω → ℝ := μ[H | m] with hG
  have hGL : MemLp G 2 μ := hHL.condExp (by norm_num)
  have hGm : StronglyMeasurable[m] G := stronglyMeasurable_condExp
  obtain ⟨g, hg, hgG⟩ := (hm ▸ hGm).exists_eq_measurable_comp
  have hGw : ∀ p, G p = g (w p) := fun p => congrFun hgG p
  -- the test function `φ = θ g`
  set ψ : R → ℝ := fun y => θ y * g y with hψ
  have hψm : Measurable ψ := hθ.mul hg.measurable
  set φ : Ω → ℝ := fun p => ψ (w p) with hφ
  have hφm : Measurable φ := hψm.comp hw
  have hφL : MemLp φ 2 μ := by
    refine (hGL.const_mul n).of_le hφm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [hφ, hψ, ← hGw p, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (hθn _).1]
    exact (hθn _).2.trans (le_abs_self n)
  have hφcomap : StronglyMeasurable[m] φ :=
    (hψm.comp (by rw [hm]; exact comap_measurable w)).stronglyMeasurable
  have hφH : Integrable (φ * H) μ := hφL.integrable_mul hHL
  have hpull : ∫ p, φ p * G p ∂μ = ∫ p, φ p * H p ∂μ := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hφcomap hφH (hHL.integrable (by norm_num))
    calc ∫ p, φ p * G p ∂μ = ∫ p, (μ[φ * H | m]) p ∂μ := (integral_congr_ae h1).symm
      _ = ∫ p, φ p * H p ∂μ := integral_condExp hmle
  -- pass to the two samples
  have hm1 : Measurable fun r : Ω × X => (w r.1, r.2) := by fun_prop
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have hφF : Integrable (fun p => φ p * F₀ p) μ := hφL.integrable_mul hF₀
  have hψI : Integrable ψ (μ.map w) := by
    rw [integrable_map_measure hψm.aestronglyMeasurable hw.aemeasurable]
    exact hφL.integrable (by norm_num)
  have hI1 : Integrable (fun r : Ω × X => φ r.1 * F₀ r.1) (μ ⊗ₘ κ) := by
    have h1 : Integrable (fun p => φ p * F₀ p) ((μ ⊗ₘ κ).map Prod.fst) := by rwa [hfst]
    exact h1.comp_measurable measurable_fst
  have hP : Integrable (fun q : R × X => ψ q.1 * F q.2) ((μ.map w).prod Q) :=
    hψI.mul_prod (hF.integrable (by norm_num))
  have hI2 : Integrable (fun r : Ω × X => φ r.1 * F r.2) (μ ⊗ₘ κ) := by
    rw [← hlaw] at hP
    exact hP.comp_measurable hm1
  have hE1 : ∫ r, φ r.1 * F₀ r.1 ∂(μ ⊗ₘ κ) = ∫ p, φ p * F₀ p ∂μ := by
    have h1 : AEStronglyMeasurable (fun p => φ p * F₀ p) ((μ ⊗ₘ κ).map Prod.fst) := by
      rw [hfst]; exact hφF.aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable h1, hfst]
  have hE2 : ∫ r, φ r.1 * F r.2 ∂(μ ⊗ₘ κ) = (∫ p, φ p ∂μ) * e := by
    have h1 : AEStronglyMeasurable (fun q : R × X => ψ q.1 * F q.2)
        ((μ ⊗ₘ κ).map fun r => (w r.1, r.2)) := by
      rw [hlaw]; exact hP.aestronglyMeasurable
    have h2 := integral_map hm1.aemeasurable h1
    rw [hlaw, integral_prod_mul, integral_map hw.aemeasurable hψm.aestronglyMeasurable] at h2
    exact h2.symm
  have hreal : ∫ p, φ p * G p ∂μ = ∫ r, φ r.1 * (F₀ r.1 - F r.2) ∂(μ ⊗ₘ κ) := by
    simp only [mul_sub]
    rw [integral_sub hI1 hI2, hE1, hE2, hpull, ← integral_mul_const]
    simp only [hH, mul_sub]
    exact integral_sub hφF ((hφL.integrable (by norm_num)).mul_const e)
  set T : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (θ (w p)) * ‖G p‖ₑ ^ 2 ∂μ with hT
  set A : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (θ (w p)) * ((∫⁻ x, b (w p, x) ∂Q) * a p) ∂μ with hA
  have hGG : ∀ p, ENNReal.ofReal (φ p * G p) = ENNReal.ofReal (θ (w p)) * ‖G p‖ₑ ^ 2 := by
    intro p
    have : φ p * G p = θ (w p) * G p ^ 2 := by simp only [hφ, hψ, hGw]; ring
    rw [this, ENNReal.ofReal_mul (hθn _).1, ← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
  have hnn : ∀ p, 0 ≤ φ p * G p := fun p => by
    have : φ p * G p = θ (w p) * G p ^ 2 := by simp only [hφ, hψ, hGw]; ring
    rw [this]; exact mul_nonneg (hθn _).1 (sq_nonneg _)
  have hφG : Integrable (fun p => φ p * G p) μ := hφL.integrable_mul hGL
  have hTreal : T = ENNReal.ofReal (∫ p, φ p * G p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφG (Filter.Eventually.of_forall hnn)]
    exact lintegral_congr fun p => (hGG p).symm
  have hTfin : T ≠ ∞ := by rw [hTreal]; exact ENNReal.ofReal_ne_top
  -- Cauchy-Schwarz on the two samples
  set B : R → ℝ≥0∞ := fun y => ∫⁻ x, b (y, x) ∂Q with hB
  have hBm : Measurable B := hb.lintegral_prod_right'
  set f₁ : Ω × X → ℝ≥0∞ := fun r =>
    (ENNReal.ofReal (θ (w r.1)) * (B (w r.1) * a r.1)) ^ (1 / 2 : ℝ) with hf₁
  set f₂ : Ω × X → ℝ≥0∞ := fun r =>
    (ENNReal.ofReal (θ (w r.1)) * ‖g (w r.1)‖ₑ ^ 2 * (b (w r.1, r.2) / B (w r.1))) ^ (1 / 2 : ℝ)
    with hf₂
  have hθm : Measurable fun y => ENNReal.ofReal (θ y) := hθ.ennreal_ofReal
  have hgm : Measurable fun y => ‖g y‖ₑ := hg.measurable.enorm
  have hu₁ : Measurable fun p => ENNReal.ofReal (θ (w p)) * (B (w p) * a p) :=
    (hθm.comp hw).mul ((hBm.comp hw).mul ha)
  have hu₂ : Measurable fun q : R × X =>
      ENNReal.ofReal (θ q.1) * ‖g q.1‖ₑ ^ 2 * (b q / B q.1) :=
    ((hθm.comp measurable_fst).mul ((hgm.comp measurable_fst).pow_const 2)).mul
      (hb.div (hBm.comp measurable_fst))
  have hf₁m : Measurable f₁ := (hu₁.comp measurable_fst).pow_const _
  have hf₂m : Measurable f₂ := (hu₂.comp hm1).pow_const _
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hS₁ : ∫⁻ r, f₁ r ^ (2 : ℝ) ∂(μ ⊗ₘ κ) = A := by
    simp only [hf₁, hsq]
    exact lintegral_first hu₁
  have hS₂ : ∫⁻ r, f₂ r ^ (2 : ℝ) ∂(μ ⊗ₘ κ) ≤ T := by
    simp only [hf₂, hsq]
    rw [lintegral_pair (f := fun q : R × X =>
      ENNReal.ofReal (θ q.1) * ‖g q.1‖ₑ ^ 2 * (b q / B q.1)) hw hlaw hu₂]
    refine lintegral_mono fun p => ?_
    have hbp : Measurable fun x => b (w p, x) := hb.comp measurable_prodMk_left
    simp only [ENNReal.div_eq_inv_mul]
    rw [lintegral_const_mul _ (hbp.const_mul _), lintegral_const_mul _ hbp, hGw p]
    refine mul_le_of_le_one_right' ?_
    exact ENNReal.inv_mul_le_one _
  -- the two exceptional cases of the weight `B`
  have hz : ∀ᵐ r ∂(μ ⊗ₘ κ), B (w r.1) = 0 → b (w r.1, r.2) = 0 := by
    have hN : Measurable fun q : R × X => ({y | B y = 0}.indicator 1 q.1 : ℝ≥0∞) * b q :=
      ((measurable_one.indicator (hBm (measurableSet_singleton 0))).comp measurable_fst).mul hb
    have h0 : ∫⁻ r, ({y | B y = 0}.indicator 1 (w r.1) : ℝ≥0∞) * b (w r.1, r.2) ∂(μ ⊗ₘ κ) = 0 := by
      rw [lintegral_pair (f := fun q : R × X => ({y | B y = 0}.indicator 1 q.1 : ℝ≥0∞) * b q)
        hw hlaw hN]
      refine (lintegral_congr fun p => ?_).trans lintegral_zero
      have hbp : Measurable fun x => b (w p, x) := hb.comp measurable_prodMk_left
      simp only
      rw [lintegral_const_mul _ hbp]
      by_cases hp : B (w p) = 0
      · exact mul_eq_zero_of_right _ hp
      · rw [Set.indicator_of_notMem (show w p ∉ {y | B y = 0} from hp), zero_mul]
    filter_upwards [(lintegral_eq_zero_iff (hN.comp hm1)).1 h0] with r hr h1
    have h2 : ({y | B y = 0}.indicator 1 (w r.1) : ℝ≥0∞) * b (w r.1, r.2) = 0 := hr
    rwa [Set.indicator_of_mem (show w r.1 ∈ {y | B y = 0} from h1), Pi.one_apply, one_mul] at h2
  by_cases hAtop : A = ∞
  · rw [hAtop, ENNReal.top_rpow_of_pos (by norm_num), top_add]; exact le_top
  have hfin : ∀ᵐ r ∂(μ ⊗ₘ κ), ENNReal.ofReal (θ (w r.1)) * (B (w r.1) * a r.1) < ∞ := by
    refine ae_lt_top (hu₁.comp measurable_fst) ?_
    have := lintegral_first (μ := μ) (κ := κ) hu₁
    exact (this.trans_ne hAtop)
  set f₃ : Ω × X → ℝ≥0∞ := fun r => (ENNReal.ofReal (θ (w r.1)) * ex r) ^ (1 / 2 : ℝ) with hf₃
  set f₄ : Ω × X → ℝ≥0∞ := fun r =>
    (ENNReal.ofReal (θ (w r.1)) * ‖g (w r.1)‖ₑ ^ 2) ^ (1 / 2 : ℝ) with hf₄
  have hu₄ : Measurable fun p => ENNReal.ofReal (θ (w p)) * ‖g (w p)‖ₑ ^ 2 :=
    (hθm.comp hw).mul ((hgm.comp hw).pow_const 2)
  have hf₃m : Measurable f₃ := ((hθm.comp (hw.comp measurable_fst)).mul hex).pow_const _
  have hf₄m : Measurable f₄ := (hu₄.comp measurable_fst).pow_const _
  set A' : ℝ≥0∞ := ∫⁻ r, ENNReal.ofReal (θ (w r.1)) * ex r ∂(μ ⊗ₘ κ) with hA'
  have hS₃ : ∫⁻ r, f₃ r ^ (2 : ℝ) ∂(μ ⊗ₘ κ) = A' := by simp only [hf₃, hsq, hA']
  have hS₄ : ∫⁻ r, f₄ r ^ (2 : ℝ) ∂(μ ⊗ₘ κ) = T := by
    simp only [hf₄, hsq]
    rw [lintegral_first hu₄]
    simp only [hT, hGw]
  have hle : ∫⁻ r, ‖φ r.1 * (F₀ r.1 - F r.2)‖ₑ ∂(μ ⊗ₘ κ) ≤
      ∫⁻ r, ((f₁ * f₂) r + (f₃ * f₄) r) ∂(μ ⊗ₘ κ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h, hz, hfin] with r hr hzr hfr
    have h12 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    have h1 : ‖φ r.1‖ₑ ^ 2 =
        ENNReal.ofReal (θ (w r.1)) * (ENNReal.ofReal (θ (w r.1)) * ‖g (w r.1)‖ₑ ^ 2) := by
      simp only [hφ, hψ, enorm_mul, Real.enorm_of_nonneg (hθn _).1]
      ring
    have h5 : ‖φ r.1 * (F₀ r.1 - F r.2)‖ₑ ≤
        (‖φ r.1‖ₑ ^ 2 * (a r.1 * b (w r.1, r.2))) ^ (1 / 2 : ℝ) +
          (‖φ r.1‖ₑ ^ 2 * ex r) ^ (1 / 2 : ℝ) := by
      refine le_trans ?_ (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
      rw [h12, ENNReal.le_rpow_inv_iff (by norm_num), ENNReal.rpow_two, enorm_mul, mul_pow,
        ← mul_add]
      exact mul_le_mul_right hr _
    refine h5.trans (add_le_add ?_ (le_of_eq ?_))
    swap
    · rw [Pi.mul_apply]
      simp only [hf₃, hf₄]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h1]
      ring_nf
    rw [Pi.mul_apply]
    simp only [hf₁, hf₂]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [h1]
    by_cases hB0 : B (w r.1) = 0
    · simp [hzr hB0]
    by_cases hBt : B (w r.1) = ∞
    · have h2 : ENNReal.ofReal (θ (w r.1)) = 0 ∨ a r.1 = 0 := by
        by_contra! hne
        rw [hBt, ENNReal.top_mul hne.2, ENNReal.mul_top hne.1] at hfr
        exact lt_irrefl _ hfr
      rcases h2 with h2 | h2 <;> simp [h2]
    · refine le_of_eq ?_
      have h3 : b (w r.1, r.2) = B (w r.1) * (b (w r.1, r.2) / B (w r.1)) :=
        (ENNReal.mul_div_cancel hB0 hBt).symm
      conv_lhs => rw [h3]
      ring
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ ⊗ₘ κ) Real.HolderConjugate.two_two
    hf₁m.aemeasurable hf₂m.aemeasurable
  rw [hS₁] at hCS
  have hCS' := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ ⊗ₘ κ) Real.HolderConjugate.two_two
    hf₃m.aemeasurable hf₄m.aemeasurable
  rw [hS₃, hS₄] at hCS'
  have hTle : T ≤ (A ^ (1 / 2 : ℝ) + A' ^ (1 / 2 : ℝ)) * T ^ (1 / 2 : ℝ) := by
    calc T ≤ ∫⁻ r, ‖φ r.1 * (F₀ r.1 - F r.2)‖ₑ ∂(μ ⊗ₘ κ) := by
          rw [hTreal, hreal]
          exact (Real.ofReal_le_enorm _).trans (enorm_integral_le_lintegral_enorm _)
      _ ≤ _ := hle
      _ = _ := lintegral_add_left (hf₁m.mul hf₂m) _
      _ ≤ A ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) + A' ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
        add_le_add (hCS.trans (by gcongr)) hCS'
      _ = _ := (add_mul _ _ _).symm
  by_cases hT0 : T = 0
  · rw [hT0, ENNReal.zero_rpow_of_pos (by norm_num)]; exact zero_le
  have h3 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) ≤
      (A ^ (1 / 2 : ℝ) + A' ^ (1 / 2 : ℝ)) * T ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
    simpa using hTle
  refine (ENNReal.mul_le_mul_iff_left ?_ ?_).1 h3
  · simp [hT0, hTfin]
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hTfin

/-- The estimate for every weight. -/
theorem projection_le (hw : Measurable w)
    (hlaw : ((μ ⊗ₘ κ).map fun r => (w r.1, r.2)) = (μ.map w).prod Q)
    {F₀ : Ω → ℝ} (hF₀ : MemLp F₀ 2 μ) {F : X → ℝ} (hF : MemLp F 2 Q)
    {a : Ω → ℝ≥0∞} (ha : Measurable a) {b : R × X → ℝ≥0∞} (hb : Measurable b)
    {ex : Ω × X → ℝ≥0∞} (hex : Measurable ex)
    (h : ∀ᵐ r ∂(μ ⊗ₘ κ), ‖F₀ r.1 - F r.2‖ₑ ^ 2 ≤ a r.1 * b (w r.1, r.2) + ex r)
    {Θ : R → ℝ≥0∞} (hΘ : Measurable Θ) :
    (∫⁻ p, Θ (w p) * ‖(μ[fun p => F₀ p - ∫ x, F x ∂Q |
        MeasurableSpace.comap w inferInstance]) p‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ p, Θ (w p) * ((∫⁻ x, b (w p, x) ∂Q) * a p) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ r, Θ (w r.1) * ex r ∂(μ ⊗ₘ κ)) ^ (1 / 2 : ℝ) := by
  have h12 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [h12, ENNReal.rpow_inv_le_iff (by norm_num), ← h12]
  set G : Ω → ℝ := μ[fun p => F₀ p - ∫ x, F x ∂Q | MeasurableSpace.comap w inferInstance] with hG
  have hGm : Measurable G :=
    (stronglyMeasurable_condExp.mono hw.comap_le).measurable
  have hsup : ∀ x : ℝ≥0∞, x = ⨆ n : ℕ, min x n := fun x => by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have h1 : ∀ p, Θ (w p) * ‖G p‖ₑ ^ 2 = ⨆ n : ℕ, min (Θ (w p)) n * ‖G p‖ₑ ^ 2 := fun p => by
    rw [← ENNReal.iSup_mul, ← hsup]
  simp only [h1]
  rw [lintegral_iSup]
  · refine iSup_le fun n => ?_
    have hθ : Measurable fun y => (min (Θ y) n).toReal := (hΘ.min measurable_const).ennreal_toReal
    have hne : ∀ y, min (Θ y) (n : ℝ≥0∞) ≠ ∞ := fun y =>
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
    have h2 := projection_bounded rfl hw hlaw hF₀ hF ha hb hex h hθ (n := n) fun y =>
      ⟨ENNReal.toReal_nonneg, by
        simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (Θ y) n)⟩
    simp only [ENNReal.ofReal_toReal (hne _)] at h2
    rw [← ENNReal.rpow_inv_le_iff (by norm_num), ← h12]
    refine h2.trans ?_
    gcongr <;> exact min_le_left _ _
  · exact fun n => ((hΘ.comp hw).min measurable_const).mul (hGm.enorm.pow_const 2)
  · intro n k hnk p
    exact mul_le_mul_left (min_le_min_left _ (by exact_mod_cast hnk)) _

end Abstract

/-! ## The query set -/

section Query

variable {Ξ I : Type*} [MeasurableSpace Ξ] {S : I → Type*} [∀ i, MeasurableSpace (S i)]

theorem measurableSet_mem_queried (i : I) : MeasurableSet {w : Record Ξ S | i ∈ w.queried} := by
  have h0 : MeasurableSet {s : Σ i, S i | s.1 = i} := by
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    change MeasurableSet {y : S j | j = i}
    exact MeasurableSet.const _
  have h1 : MeasurableSet {q : Σ n, ReadData S n | ∃ k, (q.2 k).1 = i} := by
    refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
    change MeasurableSet {y : ReadData S n | ∃ k, (y k).1 = i}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k =>
      (measurable_pi_apply (X := fun _ : Fin n => Σ i, S i) k) h0
  exact measurable_snd h1

end Query

/-- PROJ, both forms. -/
theorem RecordProjection : RecordProjection.Stmt := by
  classical
  intro I J Ξ 𝓑 _ _ _ _ S _ _ ν _ Q _ P κ hw hκ hlaw m T D hm hT hD F hFm hF good G₁ G₂ lam g₂
    hgood hG₁ hG₂ hg₂ hchange proj main bad
  set μ : Measure (Ξ × ∀ i, S i) := ν.prod Q with hμ
  have hsnd : μ.map Prod.snd = Q := by simp [hμ]
  have hF₀ : MemLp (fun p : Ξ × (∀ i, S i) => F p.2) 2 μ := by
    have h1 : MemLp F 2 (μ.map Prod.snd) := by rwa [hsnd]
    exact h1.comp_of_map measurable_snd.aemeasurable
  -- sums over the random finite set
  have hsumeq : ∀ (b : 𝓑) (f : J → ℝ≥0∞) (w : Record Ξ S),
      ∑ j ∈ D b w, f j = ∑' j, if j ∈ D b w then f j else 0 := fun b f w => by
    rw [tsum_eq_sum (s := D b w) fun j hj => ite_eq_right hj]
    exact Finset.sum_congr rfl fun j hj => (ite_eq_left hj).symm
  have hsum : ∀ (b : 𝓑) (f : J → (∀ i, S i) → ℝ≥0∞), (∀ j, Measurable (f j)) →
      Measurable fun q : Record Ξ S × (∀ i, S i) => ∑ j ∈ D b q.1, f j q.2 := fun b f hf => by
    simp only [hsumeq]
    exact Measurable.tsum fun j =>
      Measurable.ite (measurable_fst (hD b j)) ((hf j).comp measurable_snd) measurable_const
  have hpair : ∀ b, Measurable fun p : Ξ × (∀ i, S i) => ((P b).recordMap p, p.2) := fun b =>
    (hw b).prodMk measurable_snd
  have hT1 : ∀ b, Measurable ((T b).indicator (1 : Record Ξ S → ℝ≥0∞)) := fun b =>
    measurable_one.indicator (hT b)
  have hgood1 : Measurable (good.indicator (1 : (∀ i, S i) → ℝ≥0∞)) :=
    measurable_one.indicator hgood
  set a : 𝓑 → (Ξ × ∀ i, S i) → ℝ≥0∞ := fun b p => lam * (good.indicator 1 p.2 *
    ((T b).indicator 1 ((P b).recordMap p) * ∑ j ∈ D b ((P b).recordMap p), G₁ j p.2)) with ha
  have ham : ∀ b, Measurable (a b) := fun b => by
    refine Measurable.const_mul ((hgood1.comp measurable_snd).mul
      (((hT1 b).comp (hw b)).mul ?_)) _
    exact (hsum b G₁ hG₁).comp (hpair b)
  set badSet : 𝓑 → Set ((Ξ × ∀ i, S i) × ∀ i, S i) := fun b =>
    {r | ¬ (r.1.2 ∈ good ∧ r.2 ∈ good ∧ (P b).recordMap r.1 ∈ T b)} with hbad
  have hbadm : ∀ b, MeasurableSet (badSet b) := fun b =>
    (((measurable_snd.comp measurable_fst) hgood).inter
      ((measurable_snd hgood).inter (((hw b).comp measurable_fst) (hT b)))).compl
  have hdiff : Measurable fun r : (Ξ × ∀ i, S i) × ∀ i, S i =>
      ENNReal.ofReal ((F r.1.2 - F r.2) ^ 2) := by fun_prop
  set ex : 𝓑 → ((Ξ × ∀ i, S i) × ∀ i, S i) → ℝ≥0∞ := fun b =>
    (badSet b).indicator fun r => ENNReal.ofReal ((F r.1.2 - F r.2) ^ 2) with hexd
  have hexm : ∀ b, Measurable (ex b) := fun b => hdiff.indicator (hbadm b)
  have hen : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
  have key : ∀ b, ∀ᵐ r ∂(μ ⊗ₘ κ b), ‖F r.1.2 - F r.2‖ₑ ^ 2 ≤
      a b r.1 * (∑ j ∈ D b ((P b).recordMap r.1), G₂ j r.2) + ex b r := fun b => by
    filter_upwards [hchange b] with r hr
    rw [hen]
    by_cases hb : r ∈ badSet b
    · simp only [hexd, Set.indicator_of_mem hb]
      exact le_add_self
    · have hb' : r.1.2 ∈ good ∧ r.2 ∈ good ∧ (P b).recordMap r.1 ∈ T b := not_not.1 hb
      refine (hr hb'.1 hb'.2.1 hb'.2.2).trans (le_trans (le_of_eq ?_) le_self_add)
      simp only [ha, Set.indicator_of_mem hb'.1, Set.indicator_of_mem hb'.2.2, Pi.one_apply,
        one_mul]
  set pr : 𝓑 → ℝ≥0∞ := fun b => ∫⁻ p, m b ((P b).recordMap p) * ENNReal.ofReal
      (μ[fun p => F p.2 - ∫ x, F x ∂Q |
        MeasurableSpace.comap (P b).recordMap inferInstance] p ^ 2) ∂μ with hpr
  set mn : 𝓑 → ℝ≥0∞ := fun b => ∫⁻ p, good.indicator 1 p.2 *
      ((T b).indicator 1 ((P b).recordMap p) * m b ((P b).recordMap p) *
        (D b ((P b).recordMap p)).card * ∑ j ∈ D b ((P b).recordMap p), G₁ j p.2) ∂μ with hmn
  set bd : 𝓑 → ℝ≥0∞ := fun b => ∫⁻ r, m b ((P b).recordMap r.1) * ex b r ∂(μ ⊗ₘ κ b) with hbd
  have hone : ∀ b, pr b ^ (1 / 2 : ℝ) ≤
      (lam * g₂ * mn b) ^ (1 / 2 : ℝ) + bd b ^ (1 / 2 : ℝ) := fun b => by
    have := hκ b
    have h1 := projection_le (hw b) (hlaw b) hF₀ hF (ham b) (hsum b G₂ hG₂) (hexm b) (key b) (hm b)
    simp only [hen] at h1
    refine h1.trans (add_le_add_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
    have hmnm : Measurable fun p : Ξ × (∀ i, S i) => good.indicator (1 : (∀ i, S i) → ℝ≥0∞) p.2 *
        ((T b).indicator 1 ((P b).recordMap p) * m b ((P b).recordMap p) *
          (D b ((P b).recordMap p)).card * ∑ j ∈ D b ((P b).recordMap p), G₁ j p.2) := by
      refine (hgood1.comp measurable_snd).mul ((((hT1 b).comp (hw b)).mul ((hm b).comp (hw b))).mul
        ?_ |>.mul ((hsum b G₁ hG₁).comp (hpair b)))
      have h2 := (hsum b (fun _ _ => 1) fun _ => measurable_const).comp (hpair b)
      simpa [Function.comp_def] using h2
    rw [hmn, ← lintegral_const_mul _ hmnm]
    refine lintegral_mono fun p => ?_
    have h2 : ∫⁻ x, ∑ j ∈ D b ((P b).recordMap p), G₂ j x ∂Q ≤
        (D b ((P b).recordMap p)).card * g₂ := by
      rw [lintegral_finsetSum _ fun j _ => hG₂ j]
      refine (Finset.sum_le_sum fun j _ => hg₂ j).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    calc m b ((P b).recordMap p) *
          ((∫⁻ x, ∑ j ∈ D b ((P b).recordMap p), G₂ j x ∂Q) * a b p) ≤
        m b ((P b).recordMap p) * ((D b ((P b).recordMap p)).card * g₂ * a b p) := by gcongr
      _ = _ := by simp only [ha]; ring
  have hmain : main = ∑' b, mn b := by
    simp only [main, hmn, ← ENNReal.tsum_mul_left]
    refine lintegral_tsum fun b => Measurable.aemeasurable ?_
    refine (hgood1.comp measurable_snd).mul ((((hT1 b).comp (hw b)).mul ((hm b).comp (hw b))).mul
      ?_ |>.mul ((hsum b G₁ hG₁).comp (hpair b)))
    have h2 := (hsum b (fun _ _ => 1) fun _ => measurable_const).comp (hpair b)
    simpa [Function.comp_def] using h2
  have hbadeq : bad = ∑' b, bd b := by
    refine tsum_congr fun b => lintegral_congr fun r => ?_
    by_cases hb : r ∈ badSet b
    · simp only [hexd, Set.indicator_of_mem hb]
      exact Set.indicator_of_mem hb _
    · simp only [hexd, Set.indicator_of_notMem hb, mul_zero]
      exact Set.indicator_of_notMem hb _
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hA : proj ≤ 2 * lam * g₂ * main + 2 * bad := by
    have h1 : ∀ b, pr b ≤ 2 * lam * g₂ * mn b + 2 * bd b := fun b => by
      rw [← hsq (pr b)]
      refine (ENNReal.rpow_le_rpow (hone b) (by norm_num)).trans ?_
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)).trans (le_of_eq ?_)
      rw [hsq, hsq]
      norm_num
      ring
    refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hmain, hbadeq]
  refine ⟨hA, fun hg hTu => ?_, fun N g₁ hN hvisit hg₁ => hA.trans ?_⟩
  · have h0 : ∀ b, bd b = 0 := fun b => by
      have h1 : badSet b = ∅ := by
        ext r; simp [hbad, hg, hTu b]
      simp [hbd, hexd, h1]
    have h1 : ∀ b, pr b ≤ lam * g₂ * mn b := fun b => by
      have h2 := hone b
      rw [h0 b, ENNReal.zero_rpow_of_pos (by norm_num), add_zero] at h2
      exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h2
    refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left, hmain]
  · refine add_le_add_left ?_ _
    -- the bounds for the number of indices and for the visits
    set V : 𝓑 → J → (Ξ × ∀ i, S i) → ℝ≥0∞ := fun b j p =>
      {w | w ∈ T b ∧ j ∈ D b w}.indicator (m b) ((P b).recordMap p) with hV
    have hVm : ∀ b j, Measurable (V b j) := fun b j =>
      ((hm b).indicator ((hT b).inter (hD b j))).comp (hw b)
    have h1 : main ≤ ∫⁻ p, N * (good.indicator 1 p.2 * ∑' j, G₁ j p.2 * ∑' b, V b j p) ∂μ := by
      refine lintegral_mono fun p => ?_
      simp only [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun b => ?_
      by_cases hb : (P b).recordMap p ∈ T b
      · rw [hsumeq, Set.indicator_of_mem hb, Pi.one_apply, one_mul, ← ENNReal.tsum_mul_left,
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hj : j ∈ D b ((P b).recordMap p)
        · have h2 : V b j p = m b ((P b).recordMap p) :=
            Set.indicator_of_mem (s := {w | w ∈ T b ∧ j ∈ D b w}) ⟨hb, hj⟩ _
          rw [ite_eq_left hj, h2]
          calc _ ≤ good.indicator 1 p.2 * (m b ((P b).recordMap p) * N * G₁ j p.2) := by
                gcongr; exact hN b _ hb
            _ = _ := by ring
        · simp [hj]
      · simp [Set.indicator_of_notMem hb]
    have h2 : Measurable fun p : Ξ × (∀ i, S i) =>
        good.indicator (1 : (∀ i, S i) → ℝ≥0∞) p.2 * ∑' j, G₁ j p.2 * ∑' b, V b j p :=
      (hgood1.comp measurable_snd).mul (Measurable.tsum fun j =>
        ((hG₁ j).comp measurable_snd).mul (Measurable.tsum fun b => hVm b j))
    have h3 : ∫⁻ p, good.indicator (1 : (∀ i, S i) → ℝ≥0∞) p.2 * ∑' j, G₁ j p.2 * ∑' b, V b j p ∂μ ≤
        N * g₁ := by
      rw [hμ, lintegral_prod_symm _ h2.aemeasurable]
      refine le_trans ?_ (mul_le_mul_right hg₁ N)
      rw [← lintegral_const_mul _ ((Measurable.tsum hG₁).indicator hgood)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ good
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        have h4 : ∀ j b, Measurable fun ξ => V b j (ξ, x) := fun j b =>
          (hVm b j).comp measurable_prodMk_right
        rw [lintegral_tsum fun j =>
          ((Measurable.tsum fun b => h4 j b).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [lintegral_const_mul _ (Measurable.tsum fun b => h4 j b),
          lintegral_tsum fun b => (h4 j b).aemeasurable, mul_comm]
        gcongr
        exact hvisit x hx j
      · simp [Set.indicator_of_notMem hx]
    calc 2 * lam * g₂ * main ≤ 2 * lam * g₂ * (N * (N * g₁)) := by
          gcongr
          refine h1.trans ?_
          rw [lintegral_const_mul _ h2]
          gcongr
      _ = _ := by ring

end HDHC
