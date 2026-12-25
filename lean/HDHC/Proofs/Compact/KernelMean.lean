module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Young's inequality for `kernelMean`

Shared facts of the part Compact.

The change of variables `kernelMean χ L g x = ∫ w, χ w • g (x - L w)`, the Cauchy–Schwarz
(Jensen) bound of a mean by the mean of the power, Young's inequality in `L^p(dx)`, and the second
moment of a mean of a random field. No integrability of `g` is assumed unless it is stated.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal Convolution

namespace HDHC

variable {d : ℕ}

/-! ## Jensen's inequality for a weight -/

/-- Hölder with a weight: `(∫ κ f)^p ≤ (∫ κ)^(p-1) ∫ κ f^p` for `p ≥ 1`. -/
theorem rpow_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p)
    {κ f : α → ℝ≥0∞} (hκ : AEMeasurable κ μ) (hf : AEMeasurable f μ) :
    (∫⁻ y, κ y * f y ∂μ) ^ p ≤ (∫⁻ y, κ y ∂μ) ^ (p - 1) * ∫⁻ y, κ y * f y ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q := Real.conjExponent p with hq
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hsplit : ∀ y, κ y * f y = (κ y ^ (1 / p) * f y) * κ y ^ (1 / q) := by
    intro y
    rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have h1 : AEMeasurable (fun y => κ y ^ (1 / p) * f y) μ := (hκ.pow_const _).mul hf
  have h2 : AEMeasurable (fun y => κ y ^ (1 / q)) μ := hκ.pow_const _
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq h1 h2
  simp only [Pi.mul_apply] at H
  have e1 : ∀ y, (κ y ^ (1 / p) * f y) ^ p = κ y * f y ^ p := by
    intro y
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have e2 : ∀ y, (κ y ^ (1 / q)) ^ q = κ y := by
    intro y
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp_rw [← hsplit, e1, e2] at H
  calc (∫⁻ y, κ y * f y ∂μ) ^ p
      ≤ ((∫⁻ y, κ y * f y ^ p ∂μ) ^ (1 / p) * (∫⁻ y, κ y ∂μ) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow H hp0.le
    _ = (∫⁻ y, κ y ∂μ) ^ (p - 1) * ∫⁻ y, κ y * f y ^ p ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        rw [hq, Real.conjExponent]
        have : p - 1 ≠ 0 := by linarith
        field_simp

/-- Cauchy–Schwarz with a weight: `(∫ κ f)² ≤ (∫ κ) ∫ κ f²`. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {κ f : α → ℝ≥0∞}
    (hκ : AEMeasurable κ μ) (hf : AEMeasurable f μ) :
    (∫⁻ y, κ y * f y ∂μ) ^ 2 ≤ (∫⁻ y, κ y ∂μ) * ∫⁻ y, κ y * f y ^ 2 ∂μ := by
  have h := rpow_lintegral_mul_le (p := 2) (by norm_num) hκ hf
  norm_num [ENNReal.rpow_two] at h
  exact h

/-! ## The change of variables -/

theorem measurableEmbedding_mulVec {L : Mat d} (hL : L.det ≠ 0) :
    MeasurableEmbedding fun w : Vec d => L *ᵥ w := by
  have hinj : Function.Injective fun w : Vec d => L *ᵥ w :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det L).2 (isUnit_iff_ne_zero.2 hL))
  have hcont : Continuous fun w : Vec d => L *ᵥ w :=
    (Matrix.mulVecLin L).continuous_of_finiteDimensional
  exact hcont.measurableEmbedding hinj

theorem integral_comp_mulVec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Mat d}
    (hL : L.det ≠ 0) (h : Vec d → V) :
    ∫ w, h (L *ᵥ w) = |L.det|⁻¹ • ∫ y, h y := by
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hL
  have h1 := (measurableEmbedding_mulVec hL).integral_map (μ := volume) h
  have e : (fun w : Vec d => L *ᵥ w) = (Matrix.toLin' L : Vec d → Vec d) := by
    funext w; rw [Matrix.toLin'_apply]
  rw [← h1, e, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem lintegral_comp_mulVec {L : Mat d} (hL : L.det ≠ 0) (h : Vec d → ℝ≥0∞) :
    ∫⁻ w, h (L *ᵥ w) = ENNReal.ofReal |L.det|⁻¹ * ∫⁻ y, h y := by
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hL
  have h1 := (measurableEmbedding_mulVec hL).lintegral_map (μ := volume) h
  have e : (fun w : Vec d => L *ᵥ w) = (Matrix.toLin' L : Vec d → Vec d) := by
    funext w; rw [Matrix.toLin'_apply]
  rw [← h1, e, hmap, lintegral_smul_measure, abs_inv, smul_eq_mul]

/-- `w ↦ x - L w` does not send null sets to non-null preimages. -/
theorem quasiMeasurePreserving_sub_mulVec {L : Mat d} (hL : L.det ≠ 0) (x : Vec d) :
    Measure.QuasiMeasurePreserving (fun w => x - L *ᵥ w) volume volume := by
  have hmeas : Measurable fun w : Vec d => L *ᵥ w :=
    (measurableEmbedding_mulVec hL).measurable
  have h1 : Measure.QuasiMeasurePreserving (fun w : Vec d => L *ᵥ w) volume volume := by
    refine ⟨hmeas, ?_⟩
    have e : (fun w : Vec d => L *ᵥ w) = (Matrix.toLin' L : Vec d → Vec d) := by
      funext w; rw [Matrix.toLin'_apply]
    rw [e, Real.map_matrix_volume_pi_eq_smul_volume_pi hL]
    exact Measure.smul_absolutelyContinuous
  exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.comp h1

/-- `P^χ_L g (x) = ∫ χ(w) g(x - L w) dw`. -/
theorem kernelMean_eq_integral_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d → ℝ) {L : Mat d} (hL : 0 < L.det) (g : Vec d → V) (x : Vec d) :
    kernelMean χ L g x = ∫ w, χ w • g (x - L *ᵥ w) := by
  set h : Vec d → V := fun z => χ (L⁻¹ *ᵥ z) • g (x - z) with hh
  have h1 : ∀ w, h (L *ᵥ w) = χ w • g (x - L *ᵥ w) := by
    intro w
    simp only [hh, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.2 hL.ne'), Matrix.one_mulVec]
  simp_rw [← h1]
  rw [integral_comp_mulVec hL.ne' h, abs_of_pos hL, kernelMean]
  simp_rw [mul_smul]
  rw [integral_smul, ← integral_sub_left_eq_self h volume x]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hh, sub_sub_cancel]

/-- The same change of variables for integrals in `[0, ∞]`. -/
theorem lintegral_kernel_mul (χ : Vec d → ℝ) {L : Mat d} (hL : 0 < L.det) (f : Vec d → ℝ≥0∞)
    (x : Vec d) :
    ∫⁻ y, ‖L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y))‖ₑ * f y = ∫⁻ w, ‖χ w‖ₑ * f (x - L *ᵥ w) := by
  set h : Vec d → ℝ≥0∞ := fun z => ‖χ (L⁻¹ *ᵥ z)‖ₑ * f (x - z) with hh
  have h1 : ∀ w, h (L *ᵥ w) = ‖χ w‖ₑ * f (x - L *ᵥ w) := by
    intro w
    simp only [hh, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.2 hL.ne'), Matrix.one_mulVec]
  simp_rw [← h1]
  rw [lintegral_comp_mulVec hL.ne' h, abs_of_pos hL,
    ← lintegral_sub_left_eq_self h x]
  have e : ∀ y, ‖L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y))‖ₑ * f y =
      ENNReal.ofReal L.det⁻¹ * h (x - y) := by
    intro y
    simp only [hh, sub_sub_cancel]
    rw [enorm_mul, Real.enorm_of_nonneg (inv_nonneg.2 hL.le), mul_assoc]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- `kernelMean` is a convolution with the rescaled kernel. -/
theorem kernelMean_eq_convolution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d → ℝ) (L : Mat d) (g : Vec d → V) :
    kernelMean χ L g =
      (fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ z)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [sub_sub_cancel]

/-- The mean exists for a bounded measurable kernel with compact support and a locally integrable
function. -/
theorem integrable_smul_comp_sub_mulVec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Vec d → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {L : Mat d} (hL : L.det ≠ 0)
    {g : Vec d → V} (hg : LocallyIntegrable g) (x : Vec d) :
    Integrable fun w => χ w • g (x - L *ᵥ w) := by
  set h : Vec d → V := fun z => χ (L⁻¹ *ᵥ z) • g (x - z) with hh
  have h1 : ∀ w, h (L *ᵥ w) = χ w • g (x - L *ᵥ w) := by
    intro w
    simp only [hh, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.2 hL), Matrix.one_mulVec]
  have hcont : Continuous fun z : Vec d => χ (L⁻¹ *ᵥ z) :=
    hχ.comp (Matrix.mulVecLin L⁻¹).continuous_of_finiteDimensional
  have hsupp : HasCompactSupport fun z : Vec d => χ (L⁻¹ *ᵥ z) := by
    have hK : IsCompact ((fun w => L *ᵥ w) '' tsupport χ) :=
      hχs.isCompact.image (Matrix.mulVecLin L).continuous_of_finiteDimensional
    refine HasCompactSupport.intro hK fun z hz => ?_
    refine image_eq_zero_of_notMem_tsupport fun hmem => hz ⟨L⁻¹ *ᵥ z, hmem, ?_⟩
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL),
      Matrix.one_mulVec]
  have hgx : LocallyIntegrable fun z => g (x - z) := by
    have hmp : MeasurePreserving (fun z : Vec d => x - z) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have he : MeasurableEmbedding fun z : Vec d => x - z :=
      (Homeomorph.subLeft x).measurableEmbedding
    rw [MeasureTheory.locallyIntegrable_iff]
    intro K hK
    have hK' : IsCompact ((fun z => x - z) '' K) := hK.image (continuous_const.sub continuous_id)
    have h2 := (hg.integrableOn_isCompact hK')
    exact (hmp.integrableOn_image he).1 h2
  have hint : Integrable h := hgx.integrable_smul_left_of_hasCompactSupport hcont hsupp
  have hmap : Integrable h (Measure.map (fun w : Vec d => L *ᵥ w) volume) := by
    have e : (fun w : Vec d => L *ᵥ w) = (Matrix.toLin' L : Vec d → Vec d) := by
      funext w; rw [Matrix.toLin'_apply]
    rw [e, Real.map_matrix_volume_pi_eq_smul_volume_pi hL]
    exact hint.smul_measure ENNReal.ofReal_ne_top
  have h2 := (measurableEmbedding_mulVec hL).integrable_map_iff.1 hmap
  refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
  exact h1 w

/-! ## Pointwise bounds -/

theorem enorm_kernelMean_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (χ : Vec d → ℝ)
    {L : Mat d} (hL : 0 < L.det) (g : Vec d → V) (x : Vec d) :
    ‖kernelMean χ L g x‖ₑ ≤ ∫⁻ w, ‖χ w‖ₑ * ‖g (x - L *ᵥ w)‖ₑ := by
  rw [kernelMean_eq_integral_comp χ hL]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  rw [enorm_smul]

/-- `|P g (x)|^p ≤ (∫ |χ|)^(p-1) ∫ |χ(w)| |g(x - L w)|^p dw`. -/
theorem enorm_kernelMean_rpow_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Vec d → ℝ} (hχ : AEMeasurable χ) {L : Mat d} (hL : 0 < L.det) {g : Vec d → V}
    (hg : AEStronglyMeasurable g) {p : ℝ} (hp : 1 ≤ p) (x : Vec d) :
    ‖kernelMean χ L g x‖ₑ ^ p ≤
      (∫⁻ w, ‖χ w‖ₑ) ^ (p - 1) * ∫⁻ w, ‖χ w‖ₑ * ‖g (x - L *ᵥ w)‖ₑ ^ p := by
  refine (ENNReal.rpow_le_rpow (enorm_kernelMean_le χ hL g x) (by linarith)).trans ?_
  exact rpow_lintegral_mul_le hp hχ.enorm
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_mulVec hL.ne' x)).enorm

private theorem ofReal_vecNormSq_eq_sum (v : Vec d) :
    ENNReal.ofReal (vecNormSq v) = ∑ i, ‖v i‖ₑ ^ 2 := by
  rw [vecNormSq, vecDot, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_self_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]

private theorem enorm_integral_apply_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → Vec d) (i : Fin d) : ‖(∫ a, F a ∂μ) i‖ₑ ≤ ∫⁻ a, ‖F a i‖ₑ ∂μ := by
  by_cases h : Integrable F μ
  · have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm h
    simp only [ContinuousLinearMap.proj_apply] at e
    rw [← e]
    exact enorm_integral_le_lintegral_enorm _
  · simp [integral_undef h]

/-- `|∫ χ G|² ≤ (∫ |χ|) ∫ |χ| |G|²` in the Euclidean norm. No integrability is needed. -/
theorem ofReal_vecNormSq_integral_smul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {χ : α → ℝ} (hχ : AEMeasurable χ μ) {G : α → Vec d} (hG : AEMeasurable G μ) :
    ENNReal.ofReal (vecNormSq (∫ w, χ w • G w ∂μ)) ≤
      (∫⁻ w, ‖χ w‖ₑ ∂μ) * ∫⁻ w, ‖χ w‖ₑ * ENNReal.ofReal (vecNormSq (G w)) ∂μ := by
  have hGi : ∀ i, AEMeasurable (fun w => ‖G w i‖ₑ) μ := fun i =>
    ((measurable_pi_apply i).comp_aemeasurable hG).enorm
  have hm : ∀ i, AEMeasurable (fun w => ‖χ w‖ₑ * ‖G w i‖ₑ ^ 2) μ := fun i =>
    hχ.enorm.mul ((hGi i).pow_const 2)
  rw [ofReal_vecNormSq_eq_sum]
  calc ∑ i, ‖(∫ w, χ w • G w ∂μ) i‖ₑ ^ 2
      ≤ ∑ i, (∫⁻ w, ‖χ w‖ₑ ∂μ) * ∫⁻ w, ‖χ w‖ₑ * ‖G w i‖ₑ ^ 2 ∂μ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine le_trans (pow_le_pow_left' ?_ 2) (sq_lintegral_mul_le hχ.enorm (hGi i))
        refine (enorm_integral_apply_le _ i).trans (lintegral_mono fun w => ?_)
        rw [Pi.smul_apply, enorm_smul]
    _ = _ := by
        rw [← Finset.mul_sum, ← lintegral_finsetSum' _ fun i _ => hm i]
        congr 1
        refine lintegral_congr fun w => ?_
        rw [ofReal_vecNormSq_eq_sum, Finset.mul_sum]

/-- Cauchy–Schwarz for a mean of a field of vectors, in the Euclidean norm. -/
theorem ofReal_vecNormSq_kernelMean_le {χ : Vec d → ℝ} (hχ : AEMeasurable χ) {L : Mat d}
    (hL : 0 < L.det) {g : Vec d → Vec d} (hg : AEMeasurable g) (x : Vec d) :
    ENNReal.ofReal (vecNormSq (kernelMean χ L g x)) ≤
      (∫⁻ w, ‖χ w‖ₑ) * ∫⁻ w, ‖χ w‖ₑ * ENNReal.ofReal (vecNormSq (g (x - L *ᵥ w))) := by
  rw [kernelMean_eq_integral_comp χ hL]
  exact ofReal_vecNormSq_integral_smul_le hχ
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_mulVec hL.ne' x))

/-! ## Young's inequality -/

private theorem lintegral_lintegral_kernel_shift {χ : Vec d → ℝ} (hχ : AEMeasurable χ)
    {L : Mat d} (hL : L.det ≠ 0) {f : Vec d → ℝ≥0∞} (hf : AEMeasurable f) :
    ∫⁻ x, ∫⁻ w, ‖χ w‖ₑ * f (x - L *ᵥ w) = (∫⁻ w, ‖χ w‖ₑ) * ∫⁻ y, f y := by
  have hmeas : Measurable fun w : Vec d => L *ᵥ w := (measurableEmbedding_mulVec hL).measurable
  have hq : Measure.QuasiMeasurePreserving (fun q : Vec d × Vec d => q.1 - L *ᵥ q.2)
      (volume.prod volume) volume := by
    have hfm : Measurable fun q : Vec d × Vec d => q.1 - L *ᵥ q.2 :=
      measurable_fst.sub (hmeas.comp measurable_snd)
    refine ⟨hfm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply hfm hs, Measure.prod_apply_symm (hfm hs)]
    have : ∀ w : Vec d, volume ((fun x => (x, w)) ⁻¹'
        ((fun q : Vec d × Vec d => q.1 - L *ᵥ q.2) ⁻¹' s)) = 0 := by
      intro w
      have e : ((fun x => (x, w)) ⁻¹' ((fun q : Vec d × Vec d => q.1 - L *ᵥ q.2) ⁻¹' s))
          = (fun x => x - L *ᵥ w) ⁻¹' s := rfl
      rw [e, (measurePreserving_sub_right volume (L *ᵥ w)).measure_preimage hs.nullMeasurableSet,
        h0]
    simp [this]
  have hF : AEMeasurable (Function.uncurry fun x w : Vec d => ‖χ w‖ₑ * f (x - L *ᵥ w))
      (volume.prod volume) :=
    (hχ.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hf.comp_quasiMeasurePreserving hq)
  rw [lintegral_lintegral_swap hF, ← lintegral_mul_const'' _ hχ.enorm]
  refine lintegral_congr fun w => ?_
  rw [lintegral_const_mul' _ _ enorm_ne_top,
    lintegral_sub_right_eq_self f (L *ᵥ w)]

/-- **Young's inequality**: `∫ |P g|^p ≤ (∫ |χ|)^p ∫ |g|^p` for `p ≥ 1`. -/
theorem lintegral_enorm_kernelMean_rpow_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Vec d → ℝ} (hχ : AEMeasurable χ) {L : Mat d} (hL : 0 < L.det) {g : Vec d → V}
    (hg : AEStronglyMeasurable g) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖kernelMean χ L g x‖ₑ ^ p ≤ (∫⁻ w, ‖χ w‖ₑ) ^ p * ∫⁻ y, ‖g y‖ₑ ^ p := by
  have hf : AEMeasurable fun y => ‖g y‖ₑ ^ p := hg.enorm.pow_const p
  refine (lintegral_mono fun x => enorm_kernelMean_rpow_le hχ hL hg hp x).trans ?_
  have hmeas : Measurable fun w : Vec d => L *ᵥ w :=
    (measurableEmbedding_mulVec hL.ne').measurable
  have hswap := lintegral_lintegral_kernel_shift hχ hL.ne' hf
  set A := ∫⁻ w, ‖χ w‖ₑ with hA
  by_cases hAt : A ^ (p - 1) = ∞
  · have hAtop : A = ∞ := by
      rcases ENNReal.rpow_eq_top_iff.1 hAt with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    by_cases hg0 : ∫⁻ y, ‖g y‖ₑ ^ p = 0
    · have h0 : ∀ x, ∫⁻ w, ‖χ w‖ₑ * ‖g (x - L *ᵥ w)‖ₑ ^ p = 0 := by
        intro x
        have h1 : ∀ᵐ y, ‖g y‖ₑ ^ p = 0 := (lintegral_eq_zero_iff' hf).1 hg0
        have h2 := (quasiMeasurePreserving_sub_mulVec hL.ne' x).ae h1
        refine lintegral_eq_zero_of_ae_eq_zero (h2.mono fun w hw => ?_)
        simp [hw]
      simp [h0]
    · rw [hAtop, ENNReal.top_rpow_of_pos (show 0 < p by linarith), ENNReal.top_mul hg0]
      exact le_top
  · rw [lintegral_const_mul' _ _ hAt, hswap, ← mul_assoc]
    refine mul_le_mul' (le_of_eq ?_) le_rfl
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

/-- Young's inequality in `L²` for vector fields, in the Euclidean norm. -/
theorem lintegral_vecNormSq_kernelMean_le {χ : Vec d → ℝ} (hχ : AEMeasurable χ) {L : Mat d}
    (hL : 0 < L.det) {g : Vec d → Vec d} (hg : AEMeasurable g) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (kernelMean χ L g x)) ≤
      (∫⁻ w, ‖χ w‖ₑ) ^ 2 * ∫⁻ y, ENNReal.ofReal (vecNormSq (g y)) := by
  have hf : AEMeasurable fun y => ENNReal.ofReal (vecNormSq (g y)) := by
    simp_rw [ofReal_vecNormSq_eq_sum]
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (((measurable_pi_apply i).comp_aemeasurable hg).enorm.pow_const 2)
  refine (lintegral_mono fun x => ofReal_vecNormSq_kernelMean_le hχ hL hg x).trans ?_
  have hswap := lintegral_lintegral_kernel_shift hχ hL.ne' hf
  set A := ∫⁻ w, ‖χ w‖ₑ with hA
  by_cases hAt : A = ∞
  · by_cases hg0 : ∫⁻ y, ENNReal.ofReal (vecNormSq (g y)) = 0
    · have h0 : ∀ x, ∫⁻ w, ‖χ w‖ₑ * ENNReal.ofReal (vecNormSq (g (x - L *ᵥ w))) = 0 := by
        intro x
        have h1 : ∀ᵐ y, ENNReal.ofReal (vecNormSq (g y)) = 0 := (lintegral_eq_zero_iff' hf).1 hg0
        have h2 := (quasiMeasurePreserving_sub_mulVec hL.ne' x).ae h1
        refine lintegral_eq_zero_of_ae_eq_zero (h2.mono fun w hw => ?_)
        simp [hw]
      simp [h0]
    · rw [hAt, ENNReal.top_pow two_ne_zero, ENNReal.top_mul hg0]
      exact le_top
  · rw [lintegral_const_mul' _ _ hAt, hswap, ← mul_assoc, sq]

/-- The second moment of a mean of a random vector field. -/
theorem lintegral_vecNormSq_kernelMean_random_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {χ : Vec d → ℝ} (hχ : AEMeasurable χ) {L : Mat d} (hL : 0 < L.det)
    {g : Ω → Vec d → Vec d} (hg : Measurable (Function.uncurry g)) (x : Vec d) :
    ∫⁻ s, ENNReal.ofReal (vecNormSq (kernelMean χ L (g s) x)) ∂μ ≤
      (∫⁻ w, ‖χ w‖ₑ) *
        ∫⁻ w, ‖χ w‖ₑ * ∫⁻ s, ENNReal.ofReal (vecNormSq (g s (x - L *ᵥ w))) ∂μ := by
  have hmeas : Measurable fun w : Vec d => L *ᵥ w :=
    (measurableEmbedding_mulVec hL.ne').measurable
  have hm : Measurable fun q : Ω × Vec d =>
      ENNReal.ofReal (vecNormSq (g q.1 (x - L *ᵥ q.2))) := by
    have h1 : Measurable fun q : Ω × Vec d => g q.1 (x - L *ᵥ q.2) :=
      hg.comp (measurable_fst.prodMk ((hmeas.comp measurable_snd).const_sub x))
    have h2 : Measurable fun v : Vec d => ENNReal.ofReal (vecNormSq v) := by
      unfold vecNormSq vecDot; fun_prop
    exact h2.comp h1
  have hF : AEMeasurable (Function.uncurry fun (s : Ω) (w : Vec d) =>
      ‖χ w‖ₑ * ENNReal.ofReal (vecNormSq (g s (x - L *ᵥ w)))) (μ.prod volume) :=
    (hχ.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      hm.aemeasurable
  have hs : ∀ s, Measurable (g s) := fun s => hg.comp measurable_prodMk_left
  refine (lintegral_mono fun s => ofReal_vecNormSq_kernelMean_le hχ hL
    (hs s).aemeasurable x).trans ?_
  have hF' : AEMeasurable (fun s : Ω =>
      ∫⁻ w, ‖χ w‖ₑ * ENNReal.ofReal (vecNormSq (g s (x - L *ᵥ w)))) μ := hF.lintegral_prod_right'
  rw [lintegral_const_mul'' _ hF', lintegral_lintegral_swap hF]
  refine mul_le_mul' le_rfl (le_of_eq (lintegral_congr fun w => ?_))
  rw [lintegral_const_mul' _ _ enorm_ne_top]

/-! ## The mass of the kernels -/

theorem IsBump.lintegral_enorm {χ : Vec d → ℝ} (hχ : IsBump χ) : ∫⁻ w, ‖χ w‖ₑ = 1 := by
  have hi : Integrable χ := by
    by_contra h
    have := hχ.integral
    rw [integral_undef h] at this
    exact zero_ne_one this
  have e : ∀ w, ‖χ w‖ₑ = ENNReal.ofReal (χ w) := fun w => Real.enorm_of_nonneg (hχ.nonneg w)
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hχ.nonneg),
    hχ.integral, ENNReal.ofReal_one]

/-- A kernel of class `𝔎_m` has mass at most `2^d`. -/
theorem IsKernel.lintegral_enorm_le {m : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel m χ) :
    ∫⁻ w, ‖χ w‖ₑ ≤ 2 ^ d := by
  have hb : ∀ w, |χ w| ≤ 1 := by
    intro w
    have := hχ.deriv_le 0 (Nat.zero_le _) Fin.elim0 w
    simpa [coordDeriv] using this
  set Q : Set (Vec d) := Set.univ.pi fun _ => Set.Icc (-1) 1 with hQ
  have hsupp : ∀ w, w ∉ Q → χ w = 0 := by
    intro w hw
    refine image_eq_zero_of_notMem_tsupport fun hmem => hw ?_
    obtain ⟨v, hv, e⟩ := hχ.support hmem
    rw [Matrix.one_mulVec, zero_add] at e
    subst e
    refine Set.mem_univ_pi.2 fun i => ?_
    have h1 : w i * w i ≤ vecNormSq w :=
      Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    exact ⟨by nlinarith, by nlinarith⟩
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  calc ∫⁻ w, ‖χ w‖ₑ ≤ ∫⁻ w, Q.indicator 1 w := by
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ Q
        · rw [Set.indicator_of_mem hw, Pi.one_apply, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.2 (hb w)
        · rw [hsupp w hw]; simp
    _ = 2 ^ d := by
        rw [lintegral_indicator_one hQm, hQ, volume_pi_pi]
        simp [Real.volume_Icc, one_add_one_eq_two]

theorem IsKernel.hasCompactSupport {m : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel m χ) :
    HasCompactSupport χ := IsCutoff.hasCompactSupport hχ

theorem IsBump.hasCompactSupport {χ : Vec d → ℝ} (hχ : IsBump χ) : HasCompactSupport χ := by
  have hb : Bornology.IsBounded (tsupport χ) := by
    refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun w hw => ?_
    obtain ⟨v, hv, e⟩ := hχ.support hw
    rw [Matrix.one_mulVec, zero_add] at e
    subst e
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : w i * w i ≤ vecNormSq w :=
      Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ) hb

end HDHC
