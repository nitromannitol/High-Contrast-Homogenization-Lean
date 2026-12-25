module

public import Homogenization.Sobolev.W1p.ConvexApproxSmoothing.Kernel
public import Homogenization.Sobolev.W1p.ConvolutionLp
public import Homogenization.Sobolev.W1p.GlobalAffineLp
public import Homogenization.Sobolev.W1p.GlobalMollifierLp
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Dilation followed by mollification

Helpers for `MeshDomination.Stmt` and `MeshLimit.Stmt`, Lemma `c:smooth`: the operator `g ↦ k_a ⋆ (g
∘ h)`, where `h` is the dilation with center `c` and factor `κ`. It is smooth, it tends to the
identity in `L²(ℝ^d)` as `κ → 1` and `a → 0`, and its values and derivatives are integrals of `g`
against a smooth function `ψ` and its derivatives, so that equations that `g` satisfies weakly pass
to it.
-/

public section

open MeasureTheory Filter Homogenization
open scoped ENNReal Convolution Topology

namespace HDHC.MeshDomination

noncomputable section

variable {d : ℕ}

/-! ## The kernel and the dilation -/

/-- The smooth probability kernel supported in the ball of radius `a`. -/
def smoothKernel (a : ℝ) : Homogenization.Vec d → ℝ :=
  scaledConvexApproxKernel (unitConvexApproxKernel (d := d)) a

theorem contDiff_smoothKernel (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothKernel (d := d) a) :=
  contDiff_scaledConvexApproxKernel isConvexApproxKernel_unitConvexApproxKernel a

theorem hasCompactSupport_smoothKernel {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (smoothKernel (d := d) a) :=
  hasCompactSupport_scaledConvexApproxKernel
    isConvexApproxKernel_unitConvexApproxKernel.compactSupport ha

theorem abs_le_of_smoothKernel_ne_zero {a : ℝ} (ha : 0 < a) {y : Homogenization.Vec d}
    (hy : smoothKernel a y ≠ 0) (i : Fin d) : |y i| ≤ a := by
  have h1 : unitConvexApproxKernel (a⁻¹ • y) ≠ 0 := fun h => hy (by
    rw [smoothKernel, scaledConvexApproxKernel, h, mul_zero])
  have h2 := (isConvexApproxKernel_unitConvexApproxKernel (d := d)).support_subset_closedBall
    (subset_tsupport _ h1)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
    inv_mul_le_iff₀ ha, mul_one] at h2
  exact (norm_le_pi_norm y i).trans h2

/-- The dilation with center `c` and factor `κ`. -/
def dilate (c : Homogenization.Vec d) (κ : ℝ) (y : Homogenization.Vec d) : Homogenization.Vec d :=
  c + κ • (y - c)

theorem dilate_apply (c : Homogenization.Vec d) (κ : ℝ) (y : Homogenization.Vec d) :
    dilate c κ y = c + κ • (y - c) := (rfl)

theorem dilate_dilate_inv (c : Homogenization.Vec d) {κ : ℝ} (hκ : κ ≠ 0)
    (y : Homogenization.Vec d) : dilate c κ (dilate c κ⁻¹ y) = y := by
  simp [dilate, smul_smul, mul_inv_cancel₀ hκ]

theorem dilate_inv_dilate (c : Homogenization.Vec d) {κ : ℝ} (hκ : κ ≠ 0)
    (y : Homogenization.Vec d) : dilate c κ⁻¹ (dilate c κ y) = y := by
  simp [dilate, smul_smul, inv_mul_cancel₀ hκ]

theorem continuous_dilate (c : Homogenization.Vec d) (κ : ℝ) : Continuous (dilate c κ) := by
  unfold dilate; fun_prop

theorem dilate_eq (c : Homogenization.Vec d) (κ : ℝ) :
    dilate c κ = (fun y => y + (c - κ • c)) ∘ fun y => κ • y := by
  funext y
  simp only [dilate, Function.comp_apply, smul_sub]
  abel

theorem map_dilate_volume (c : Homogenization.Vec d) {κ : ℝ} (hκ : 0 < κ) :
    Measure.map (dilate c κ) volume = ENNReal.ofReal ((κ ^ d)⁻¹) • volume := by
  rw [dilate_eq, ← Measure.map_map (measurable_add_const _) (measurable_const_smul κ),
    Measure.map_addHaar_smul _ hκ.ne', Measure.map_smul, map_add_right_eq_self,
    Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hκ d))]
  exact (measurable_add_const _).aemeasurable

theorem aemeasurable_dilate (c : Homogenization.Vec d) (κ : ℝ) :
    AEMeasurable (dilate c κ) volume := (continuous_dilate c κ).aemeasurable

theorem memLp_comp_dilate {g : Homogenization.Vec d → ℝ} (hg : MemLp g 2 volume)
    (c : Homogenization.Vec d) {κ : ℝ} (hκ : 0 < κ) : MemLp (g ∘ dilate c κ) 2 volume := by
  refine MemLp.comp_of_map ?_ (aemeasurable_dilate c κ)
  rw [map_dilate_volume c hκ]
  exact hg.smul_measure ENNReal.ofReal_ne_top

theorem eLpNorm_comp_dilate {g : Homogenization.Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) (c : Homogenization.Vec d) {κ : ℝ} (hκ : 0 < κ) :
    eLpNorm (g ∘ dilate c κ) 2 volume =
      ENNReal.ofReal ((κ ^ d)⁻¹) ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  have hg' : AEStronglyMeasurable g (Measure.map (dilate c κ) volume) := by
    rw [map_dilate_volume c hκ]
    exact hg.smul_measure _
  rw [← eLpNorm_map_measure hg' (aemeasurable_dilate c κ), map_dilate_volume c hκ,
    eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top, smul_eq_mul]
  · norm_num
  · exact hg

/-- The change of variables `z = h y`. -/
theorem integral_mul_comp_dilate (c : Homogenization.Vec d) {κ : ℝ} (hκ : 0 < κ)
    (F g : Homogenization.Vec d → ℝ) :
    ∫ y, F y * g (dilate c κ y) = (κ ^ d)⁻¹ * ∫ z, g z * F (dilate c κ⁻¹ z) := by
  set H : Homogenization.Vec d → ℝ := fun z => g z * F (dilate c κ⁻¹ z) with hH
  have h1 : ∀ y, F y * g (dilate c κ y) = H (κ • y + (c - κ • c)) := by
    intro y
    have h2 : κ • y + (c - κ • c) = dilate c κ y := by rw [dilate_eq]; rfl
    rw [h2, hH]
    simp only [dilate_inv_dilate c hκ.ne']
    ring
  simp only [h1]
  rw [Measure.integral_comp_smul volume (fun w => H (w + (c - κ • c))) κ,
    integral_add_right_eq_self H, Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hκ d)),
    smul_eq_mul]

/-! ## The smoothing operator -/

/-- The mollification at the radius `a` of `g ∘ h`, where `h` is the dilation `(c, κ)`. -/
def smoothing (c : Homogenization.Vec d) (κ a : ℝ) (g : Homogenization.Vec d → ℝ) :
    Homogenization.Vec d → ℝ :=
  smoothKernel a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ dilate c κ)

theorem contDiff_smoothing (c : Homogenization.Vec d) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    {g : Homogenization.Vec d → ℝ} (hg : MemLp g 2 volume) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothing c κ a g) :=
  (hasCompactSupport_smoothKernel ha).contDiff_convolution_left _ (contDiff_smoothKernel a)
    ((memLp_comp_dilate hg c hκ).locallyIntegrable one_le_two)

theorem smoothing_apply (c : Homogenization.Vec d) (κ a : ℝ) (g : Homogenization.Vec d → ℝ)
    (x : Homogenization.Vec d) :
    smoothing c κ a g x = ∫ y, smoothKernel a (x - y) * g (dilate c κ y) := by
  rw [smoothing, convolution_eq_swap]
  rfl

/-- The function that the smoothing integrates against at the point `x`. -/
def smoothTest (c : Homogenization.Vec d) (κ a : ℝ) (x : Homogenization.Vec d) :
    Homogenization.Vec d → ℝ := fun z => smoothKernel a (x - dilate c κ⁻¹ z)

theorem contDiff_smoothTest (c : Homogenization.Vec d) (κ a : ℝ) (x : Homogenization.Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothTest c κ a x) := by
  refine (contDiff_smoothKernel a).comp (contDiff_const.sub ?_)
  unfold dilate
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul κ⁻¹)

theorem abs_le_of_smoothTest_ne_zero (c : Homogenization.Vec d) {κ a : ℝ} (hκ : 0 < κ)
    (ha : 0 < a) {x z : Homogenization.Vec d} (hz : smoothTest c κ a x z ≠ 0) (i : Fin d) :
    |z i - c i| ≤ κ * (|x i - c i| + a) := by
  have h := abs_le_of_smoothKernel_ne_zero ha hz i
  simp only [dilate, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have h1 : κ⁻¹ * (z i - c i) = (x i - c i) - (x i - (c i + κ⁻¹ * (z i - c i))) := by ring
  have h2 : |κ⁻¹ * (z i - c i)| ≤ |x i - c i| + a := by
    rw [h1]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ] at h2
  exact h2

theorem fderiv_smoothTest (c : Homogenization.Vec d) (κ a : ℝ) (x z e : Homogenization.Vec d) :
    fderiv ℝ (smoothTest c κ a x) z e =
      -(κ⁻¹ * fderiv ℝ (smoothKernel a) (x - dilate c κ⁻¹ z) e) := by
  have h1 : HasFDerivAt (dilate c κ⁻¹)
      (κ⁻¹ • ContinuousLinearMap.id ℝ (Homogenization.Vec d)) z :=
    (((hasFDerivAt_id z).sub_const c).const_smul κ⁻¹).const_add c
  have h2 : HasFDerivAt (smoothKernel (d := d) a)
      (fderiv ℝ (smoothKernel a) (x - dilate c κ⁻¹ z)) (x - dilate c κ⁻¹ z) :=
    ((contDiff_smoothKernel a).differentiable (by simp) _).hasFDerivAt
  have h3 := h2.comp z (h1.const_sub x)
  change (fderiv ℝ (smoothKernel a ∘ fun w => x - dilate c κ⁻¹ w) z) e = _
  rw [h3.fderiv]
  simp

theorem smoothing_eq_integral_test (c : Homogenization.Vec d) {κ : ℝ} (hκ : 0 < κ) (a : ℝ)
    (g : Homogenization.Vec d → ℝ) (x : Homogenization.Vec d) :
    smoothing c κ a g x = (κ ^ d)⁻¹ * ∫ z, g z * smoothTest c κ a x z := by
  rw [smoothing_apply, integral_mul_comp_dilate c hκ (fun y => smoothKernel a (x - y)) g]
  rfl

theorem fderiv_smoothing (c : Homogenization.Vec d) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    {g : Homogenization.Vec d → ℝ} (hg : MemLp g 2 volume) (x e : Homogenization.Vec d) :
    fderiv ℝ (smoothing c κ a g) x e =
      ∫ y, fderiv ℝ (smoothKernel a) (x - y) e * g (dilate c κ y) := by
  have hk := hasCompactSupport_smoothKernel (d := d) ha
  have hk1 : ContDiff ℝ 1 (smoothKernel (d := d) a) :=
    (contDiff_smoothKernel a).of_le (by exact_mod_cast le_top)
  have hloc : LocallyIntegrable (g ∘ dilate c κ) volume :=
    (memLp_comp_dilate hg c hκ).locallyIntegrable one_le_two
  have h := hk.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk1 hloc x
  have hex := (hk.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Homogenization.Vec d))
    (hk1.continuous_fderiv one_ne_zero) hloc x
  unfold smoothing
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  rw [← integral_sub_left_eq_self
    (fun y => fderiv ℝ (smoothKernel a) (x - y) e * g (dilate c κ y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel]
  rfl

theorem fderiv_smoothing_eq_integral_test (c : Homogenization.Vec d) {κ a : ℝ} (hκ : 0 < κ)
    (ha : 0 < a) {g : Homogenization.Vec d → ℝ} (hg : MemLp g 2 volume)
    (x e : Homogenization.Vec d) :
    fderiv ℝ (smoothing c κ a g) x e =
      -((κ ^ d)⁻¹ * κ * ∫ z, g z * fderiv ℝ (smoothTest c κ a x) z e) := by
  rw [fderiv_smoothing c hκ ha hg,
    integral_mul_comp_dilate c hκ (fun y => fderiv ℝ (smoothKernel a) (x - y) e) g]
  have h : ∀ z, g z * fderiv ℝ (smoothTest c κ a x) z e =
      -κ⁻¹ * (g z * fderiv ℝ (smoothKernel a) (x - dilate c κ⁻¹ z) e) := fun z => by
    rw [fderiv_smoothTest]; ring
  simp only [h]
  rw [integral_const_mul]
  field_simp

/-! ## Convergence in `L²` -/

private theorem tendsto_eLpNorm_comp_dilate_sub {g : Homogenization.Vec d → ℝ}
    (hg : MemLp g 2 volume) (c : Homogenization.Vec d) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (h1 : Tendsto κ atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (g ∘ dilate c (κ n) - g) 2 volume) atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun n => max (κ n) (κ n)⁻¹ - 1 with hε
  have hε0 : ∀ n, 0 ≤ ε n := by
    intro n
    rcases le_total 1 (κ n) with h | h
    · exact sub_nonneg.2 (h.trans (le_max_left _ _))
    · exact sub_nonneg.2 (((one_le_inv₀ (hκ n)).2 h).trans (le_max_right _ _))
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h2 := (h1.max (h1.inv₀ one_ne_zero)).sub_const 1
    simpa using h2
  have h3 := tendsto_eLpNorm_comp_globalAffineExpansion_sub_zero (p := 2) one_le_two
    ENNReal.ofNat_ne_top hg c hεt hε0
  have h4 : Tendsto (fun n => (2 : ℝ≥0∞) ^ d *
      eLpNorm (g ∘ globalAffineExpansion c (ε n) - g) 2 volume) atTop (𝓝 0) := by
    have h5 : (2 : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
    have := ENNReal.Tendsto.const_mul h3 (Or.inr h5)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  have h5 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < κ n := h1.eventually (eventually_gt_nhds (by norm_num))
  filter_upwards [h5] with n hn
  have hE : ∀ k : ℝ, 1 ≤ k → globalAffineExpansion c (k - 1) = dilate c k := by
    intro k _
    funext y
    simp only [globalAffineExpansion_apply, dilate, add_sub_cancel, smul_sub, sub_smul, one_smul]
    abel
  have hone : (1 : ℝ≥0∞) ≤ 2 ^ d := one_le_pow₀ one_le_two
  rcases le_total 1 (κ n) with h | h
  · have h6 : ε n = κ n - 1 := by
      change max (κ n) (κ n)⁻¹ - 1 = _
      rw [max_eq_left ((inv_le_one_of_one_le₀ h).trans h)]
    rw [h6, hE _ h]
    exact le_mul_of_one_le_left' hone
  · have h7 : (1 : ℝ) ≤ (κ n)⁻¹ := (one_le_inv₀ (hκ n)).2 h
    have h6 : ε n = (κ n)⁻¹ - 1 := by
      change max (κ n) (κ n)⁻¹ - 1 = _
      rw [max_eq_right (h.trans h7)]
    have h8 : g ∘ dilate c (κ n) - g =
        -((g ∘ dilate c (κ n)⁻¹ - g) ∘ dilate c (κ n)) := by
      funext y
      simp [dilate_inv_dilate c (hκ n).ne']
    have h9 : AEStronglyMeasurable (g ∘ dilate c (κ n)⁻¹ - g) volume :=
      ((memLp_comp_dilate hg c (inv_pos.2 (hκ n))).sub hg).aestronglyMeasurable
    rw [h6, hE _ h7, h8, eLpNorm_neg, eLpNorm_comp_dilate h9 c (hκ n)]
    refine mul_le_mul_left ?_ _
    have h10 : ENNReal.ofReal ((κ n ^ d)⁻¹) ≤ 2 ^ d := by
      have h11 : (κ n ^ d)⁻¹ ≤ 2 ^ d := by
        rw [← inv_pow]
        refine pow_le_pow_left₀ (inv_nonneg.2 (hκ n).le) ?_ d
        rw [inv_le_comm₀ (hκ n) two_pos]
        linarith
      refine (ENNReal.ofReal_le_ofReal h11).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    refine (ENNReal.rpow_le_rpow h10 (by norm_num)).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le hone (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
    rw [ENNReal.rpow_one]

/-- **Convergence.** Dilation with a factor that tends to one, then mollification with a radius
that tends to zero, converges to the identity in `L²(ℝ^d)`. -/
theorem tendsto_eLpNorm_smoothing_sub {g : Homogenization.Vec d → ℝ} (hg : MemLp g 2 volume)
    (c : Homogenization.Vec d) {κ a : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) (h1 : Tendsto κ atTop (𝓝 1))
    (ha : ∀ n, 0 < a n) (h0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (smoothing c (κ n) (a n) g - g) 2 volume) atTop (𝓝 0) := by
  have hA := tendsto_eLpNorm_comp_dilate_sub hg c hκ h1
  have hB : Tendsto (fun n => eLpNorm (fun x => (smoothKernel (a n)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) 2 volume) atTop (𝓝 0) := by
    have := tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel (p := 2)
      (isConvexApproxKernel_unitConvexApproxKernel (d := d)) one_le_two ENNReal.ofNat_ne_top hg
      one_pos h0 (Eventually.of_forall ha)
    unfold smoothKernel
    simpa only [mul_one] using this
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  have hk := hasCompactSupport_smoothKernel (d := d) (ha n)
  have hkc := (contDiff_smoothKernel (d := d) (a n)).continuous
  have hgh := memLp_comp_dilate hg c (hκ n)
  have hex : ∀ f : Homogenization.Vec d → ℝ, MemLp f 2 volume → ConvolutionExists
      (smoothKernel (a n)) f (ContinuousLinearMap.lsmul ℝ ℝ) volume := fun f hf =>
    hk.convolutionExists_left _ hkc (hf.locallyIntegrable one_le_two)
  have hdiff : MemLp (g ∘ dilate c (κ n) - g) 2 volume := hgh.sub hg
  have hsplit : smoothing c (κ n) (a n) g - g =
      (smoothKernel (a n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ dilate c (κ n) - g)) +
        fun x => (smoothKernel (a n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x := by
    have h := (hex _ hdiff).distrib_add (hex g hg)
    rw [sub_add_cancel] at h
    funext x
    rw [Pi.sub_apply, Pi.add_apply, smoothing, h, Pi.add_apply]
    ring
  have hm1 : AEStronglyMeasurable
      (smoothKernel (a n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ dilate c (κ n) - g))
      volume := (hk.continuous_convolution_left _ hkc
    (hdiff.locallyIntegrable one_le_two)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x => (smoothKernel (a n)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) volume :=
    (hk.continuous_convolution_left _ hkc
      (hg.locallyIntegrable one_le_two)).aestronglyMeasurable.sub hg.aestronglyMeasurable
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
  exact young_convolution_nonneg_integral_one_of_aemeasurable one_le_two ENNReal.ofNat_ne_top
    (scaledConvexApproxKernel_nonneg isConvexApproxKernel_unitConvexApproxKernel (ha n))
    (integrable_scaledConvexApproxKernel isConvexApproxKernel_unitConvexApproxKernel (ha n))
    (integral_scaledConvexApproxKernel isConvexApproxKernel_unitConvexApproxKernel (ha n))
    (measurable_scaledConvexApproxKernel
      isConvexApproxKernel_unitConvexApproxKernel.continuous _)
    hdiff.aestronglyMeasurable.aemeasurable

end

end HDHC.MeshDomination
