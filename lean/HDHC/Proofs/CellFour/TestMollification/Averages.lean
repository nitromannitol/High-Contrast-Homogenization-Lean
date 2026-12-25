module

public import HDHC.Defs.Cell.RefinedTests
public import HDHC.Defs.Network.Facts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averages of tests

The extension of a voltage gradient by its value at the nearest point of the cell, and its averages
against a bump in space and voltage.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution

namespace HDHC

namespace CellD.TestMollification

variable {d m : ℕ}

/-! ## The nearest point of the cell -/

/-- The nearest point of the closed cell. -/
def clamp (x : Vec d) : Vec d := fun i => max (-(1 / 2)) (min (x i) (1 / 2))

theorem clamp_mem (x : Vec d) : clamp x ∈ closedCell d := fun _ =>
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp_of_mem {x : Vec d} (hx : x ∈ closedCell d) : clamp x = x := by
  funext i
  have h := abs_le.1 (hx i)
  simp only [clamp, min_eq_left h.2, max_eq_right h.1]

theorem eucDist_clamp (x y : Vec d) : eucDist (clamp x) (clamp y) ≤ eucDist x y := by
  unfold eucDist vecNormSq vecDot
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h : |clamp x i - clamp y i| ≤ |x i - y i| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  have h2 := mul_self_le_mul_self (abs_nonneg _) h
  simpa only [abs_mul_abs_self, Pi.sub_apply] using h2

theorem eucDist_sub_le (x t : Vec d) : eucDist (x - t) x ≤ √d * ‖t‖ := by
  have h : vecNormSq (x - t - x) ≤ d * ‖t‖ ^ 2 := by
    have h1 : ∀ i ∈ Finset.univ, (x - t - x) i * (x - t - x) i ≤ ‖t‖ ^ 2 := by
      intro i _
      have h2 := mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm t i)
      rw [Real.norm_eq_abs, abs_mul_abs_self] at h2
      simp only [Pi.sub_apply, sub_sub_cancel_left, neg_mul_neg, sq]
      exact h2
    refine (Finset.sum_le_sum h1).trans_eq ?_
    simp
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg t)]

/-! ## The extension -/

/-- The field at the nearest point of the cell, as a function of space and voltage. -/
def ext (u : Vec d → Volt m → Volt m) (q : Vec d × Volt m) : Volt m := u (clamp q.1) q.2

variable {u : Vec d → Volt m → Volt m} {κ L M : ℝ}

theorem ext_lipschitz (h : IsTestFunction κ L M u) (x : Vec d) (a b : Volt m) :
    ‖ext u (x, a) - ext u (x, b)‖ ≤ L * ‖a - b‖ :=
  h.lipschitz _ (clamp_mem x) a b

theorem ext_spatial (h : IsTestFunction κ L M u) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (x y : Vec d)
    (a : Volt m) : ‖ext u (x, a) - ext u (y, a)‖ ≤ κ * eucDist x y * (M + ‖a‖) := by
  refine (h.spatial _ (clamp_mem x) _ (clamp_mem y) a).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (eucDist_clamp x y) hκ)
    (add_nonneg hM (norm_nonneg _))

theorem continuous_ext (h : IsTestFunction κ L M u) (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    Continuous (ext u) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb : ∀ q : Vec d × Volt m, ‖ext u q - ext u q₀‖ ≤
      κ * eucDist q.1 q₀.1 * (M + ‖q.2‖) + L * ‖q.2 - q₀.2‖ := by
    intro q
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ext u (q₀.1, q.2)) _).trans (add_le_add ?_ ?_)
    · exact ext_spatial h hκ hM _ _ _
    · exact ext_lipschitz h _ _ _
  have hc : Continuous fun q : Vec d × Volt m =>
      κ * eucDist q.1 q₀.1 * (M + ‖q.2‖) + L * ‖q.2 - q₀.2‖ := by
    unfold eucDist vecNormSq vecDot
    fun_prop
  have h0 := hc.tendsto q₀
  have e : eucDist q₀.1 q₀.1 = 0 := by simp [eucDist, vecNormSq, vecDot]
  rw [e, sub_self, norm_zero, mul_zero, mul_zero, zero_mul, add_zero] at h0
  exact squeeze_zero (fun _ => norm_nonneg _) hb h0

/-! ## Averages against a bump -/

section Average

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (φ : ContDiffBump (0 : Vec d × Volt m))

/-- The average of `F` around a point, with the weight of the bump. -/
def av (F : Vec d × Volt m → W) (q : Vec d × Volt m) : W :=
  ∫ s, φ.normed volume s • F (q - s)

theorem integrable_av {F : Vec d × Volt m → W} (hF : Continuous F) :
    Integrable fun s => φ.normed volume s • F s :=
  (φ.continuous_normed.smul hF).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.smul_right

theorem norm_integral_le {F : Vec d × Volt m → W} {C : ℝ}
    (h : ∀ s, ‖s‖ ≤ φ.rOut → ‖F s‖ ≤ C) : ‖∫ s, φ.normed volume s • F s‖ ≤ C := by
  have hi : Integrable fun s => φ.normed volume s * C := φ.integrable_normed.mul_const C
  refine (MeasureTheory.norm_integral_le_of_norm_le hi (ae_of_all _ fun s => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed s)]
    by_cases hs : φ.normed volume s = 0
    · simp [hs]
    refine mul_le_mul_of_nonneg_left (h s ?_) (φ.nonneg_normed s)
    have h1 : s ∈ Function.support (φ.normed volume) := hs
    rw [φ.support_normed_eq] at h1
    exact (mem_ball_zero_iff.1 h1).le
  · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem norm_av_sub_le {F F' : Vec d × Volt m → W} (hF : Continuous F) (hF' : Continuous F')
    {q q' : Vec d × Volt m} {C : ℝ} (h : ∀ s, ‖s‖ ≤ φ.rOut → ‖F (q - s) - F' (q' - s)‖ ≤ C) :
    ‖av φ F q - av φ F' q'‖ ≤ C := by
  have hc : Continuous fun s => F (q - s) := hF.comp (continuous_const.sub continuous_id)
  have hc' : Continuous fun s => F' (q' - s) := hF'.comp (continuous_const.sub continuous_id)
  unfold av
  rw [← integral_sub (integrable_av φ hc) (integrable_av φ hc')]
  simp only [← smul_sub]
  exact norm_integral_le φ h

theorem norm_av_sub_const_le [CompleteSpace W] {F : Vec d × Volt m → W} (hF : Continuous F)
    {q : Vec d × Volt m} {w : W} {C : ℝ} (h : ∀ s, ‖s‖ ≤ φ.rOut → ‖F (q - s) - w‖ ≤ C) :
    ‖av φ F q - w‖ ≤ C := by
  have e : av φ (fun _ => w) q = w := φ.integral_normed_smul volume w
  have h1 := norm_av_sub_le φ hF (F' := fun _ => w) continuous_const (q := q) (q' := q) h
  rwa [e] at h1

theorem contDiff_av [CompleteSpace W] {F : Vec d × Volt m → W} (hF : Continuous F) :
    ContDiff ℝ ∞ (av φ F) := by
  have : (volume : Measure (Vec d × Volt m)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have : (volume : Measure (Vec d × Volt m)).IsNegInvariant := by
    rw [Measure.volume_eq_prod]
    exact ⟨((Measure.measurePreserving_neg (volume : Measure (Vec d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Volt m)))).map_eq⟩
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed (hF.locallyIntegrable (μ := volume))

end Average

/-! ## The potential -/

/-- The line integral of the extension, a potential in the voltage. -/
def potential (u : Vec d → Volt m → Volt m) (q : Vec d × Volt m) : ℝ :=
  ∫ τ in (0 : ℝ)..1, inner ℝ (ext u (q.1, τ • q.2)) q.2

theorem continuous_potential (hc : Continuous (ext u)) : Continuous (potential u) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have h : Continuous fun p : (Vec d × Volt m) × ℝ => ext u (p.1.1, p.2 • p.1.2) :=
    hc.comp (by fun_prop)
  exact h.inner (by fun_prop)

theorem hasGradientAt_potential (h : IsTestFunction κ L M u) (hc : Continuous (ext u))
    (x : Vec d) (a : Volt m) :
    HasGradientAt (fun b => potential u (x, b)) (ext u (x, a)) a := by
  obtain ⟨Φ, hΦ⟩ := h.isGradient
  have e : (fun b => potential u (x, b)) = fun b => Φ (clamp x) b - Φ (clamp x) 0 := by
    funext b
    have h1 : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Φ (clamp x) (τ • b))
        (inner ℝ (ext u (x, τ • b)) b) τ := by
      intro τ
      have h2 := (hΦ _ (clamp_mem x) (τ • b)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id τ).smul_const b)
      simp only [id, one_smul] at h2
      exact h2
    have h3 : Continuous fun τ : ℝ => inner ℝ (ext u (x, τ • b)) b :=
      (hc.comp (f := fun τ : ℝ => (x, τ • b)) (by fun_prop)).inner continuous_const
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h1 τ)
      (h3.intervalIntegrable (μ := volume) 0 1)
    rw [one_smul, zero_smul] at h4
    exact h4
  rw [e]
  have h5 := (hΦ _ (clamp_mem x) a).hasFDerivAt.sub_const (Φ (clamp x) 0)
  exact hasGradientAt_iff_hasFDerivAt.2 h5

/-- The averaged potential has the averaged field as its gradient in the voltage. -/
theorem hasGradientAt_av (φ : ContDiffBump (0 : Vec d × Volt m)) (h : IsTestFunction κ L M u)
    (hc : Continuous (ext u)) (hL : 0 ≤ L) (x : Vec d) (a₀ : Volt m) :
    HasGradientAt (fun a => av φ (potential u) (x, a)) (av φ (ext u) (x, a₀)) a₀ := by
  have hsub : ∀ a : Volt m, Continuous fun s : Vec d × Volt m => (x, a) - s := fun a =>
    continuous_const.sub continuous_id
  have hF : ∀ a, Continuous fun s => φ.normed volume s • potential u ((x, a) - s) := fun a =>
    φ.continuous_normed.smul ((continuous_potential hc).comp (hsub a))
  have hF' : Continuous fun s => φ.normed volume s •
      InnerProductSpace.toDual ℝ (Volt m) (ext u ((x, a₀) - s)) :=
    φ.continuous_normed.smul
      ((InnerProductSpace.toDual ℝ (Volt m)).continuous.comp (hc.comp (hsub a₀)))
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun a s => φ.normed volume s • potential u ((x, a) - s))
    (F' := fun a s => φ.normed volume s •
      InnerProductSpace.toDual ℝ (Volt m) (ext u ((x, a) - s)))
    (x₀ := a₀) (s := Metric.ball a₀ 1)
    (bound := fun s => φ.normed volume s * (‖ext u ((x, a₀) - s)‖ + L))
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun a => (hF a).aestronglyMeasurable)
    (integrable_av φ ((continuous_potential hc).comp (hsub a₀)))
    hF'.aestronglyMeasurable
    (ae_of_all _ fun s a ha => by
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed s), LinearIsometryEquiv.norm_map]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed s)
      have h1 := ext_lipschitz h (x - s.1) (a - s.2) (a₀ - s.2)
      rw [sub_sub_sub_cancel_right] at h1
      have h2 : ‖a - a₀‖ ≤ 1 := (mem_ball_iff_norm.1 ha).le
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hL)
      rw [mul_one] at h3
      have h4 := norm_le_norm_add_norm_sub' (ext u ((x, a) - s)) (ext u ((x, a₀) - s))
      exact h4.trans (add_le_add le_rfl h3))
    ((φ.continuous_normed.mul ((hc.comp (hsub a₀)).norm.add continuous_const)
      ).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right)
    (ae_of_all _ fun s a _ => by
      have h1 := (hasGradientAt_potential h hc (x - s.1) (a - s.2)).hasFDerivAt
      have h2 := h1.comp a ((hasFDerivAt_id a).sub_const s.2)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2.const_smul (φ.normed volume s))
  refine hasGradientAt_iff_hasFDerivAt.2 (hd.congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  have hi : Integrable fun s => φ.normed volume s • ext u ((x, a₀) - s) :=
    integrable_av φ (hc.comp (hsub a₀))
  rw [ContinuousLinearMap.integral_apply
    (hF'.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right),
    InnerProductSpace.toDual_apply_apply, av, real_inner_comm, ← integral_inner hi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    real_inner_smul_right, real_inner_comm v]

/-! ## The bounds of the averaged field -/

theorem isTestFunction_av (φ : ContDiffBump (0 : Vec d × Volt m)) (h : IsTestFunction κ L M u)
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hM : 0 ≤ M) {κ' η : ℝ} (hκ' : κ ≤ κ') (hη : φ.rOut ≤ η) :
    IsTestFunction κ' L (M + η) fun x a => av φ (ext u) (x, a) := by
  have hc := continuous_ext h hκ hM
  refine ⟨⟨fun x a => av φ (potential u) (x, a), fun x _ a => ?_⟩, fun x _ a b => ?_,
    fun x _ y _ a => ?_⟩
  · exact hasGradientAt_av φ h hc hL x a
  · refine norm_av_sub_le φ hc hc fun s _ => ?_
    have h1 := ext_lipschitz h (x - s.1) (a - s.2) (b - s.2)
    rwa [sub_sub_sub_cancel_right] at h1
  · refine norm_av_sub_le φ hc hc fun s hs => ?_
    have h1 := ext_spatial h hκ hM (x - s.1) (y - s.1) (a - s.2)
    have h2 : eucDist (x - s.1) (y - s.1) = eucDist x y := by
      unfold eucDist
      rw [sub_sub_sub_cancel_right]
    rw [h2] at h1
    have h3 : ‖a - s.2‖ ≤ ‖a‖ + η :=
      (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_snd_le s).trans (hs.trans hη)))
    refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hκ' (Real.sqrt_nonneg _))
      (by linarith) (add_nonneg hM (norm_nonneg _))
      (mul_nonneg (hκ.trans hκ') (Real.sqrt_nonneg _)))

end CellD.TestMollification

end HDHC
