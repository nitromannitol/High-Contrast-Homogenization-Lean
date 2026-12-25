module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Walk.InterpolationBounds.Facts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Isotropic cutoffs, means and the potential

Helpers for nodes C11b. The derivatives of a function that is smooth on the isotropic scale `w`, the
mean `θ̄ = ρ * θ` and its derivatives, the smoothness of a mean of a continuous function, and the
continuity of the potential `Φ`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff Convolution

namespace HDHC.K9

variable {d n : ℕ}

/-! ## The norm of `Vec d` -/

theorem norm_le_eucDist (x y : Vec d) : ‖x - y‖ ≤ eucDist x y := by
  refine (pi_norm_le_iff_of_nonneg (eucDist_nonneg _ _)).2 fun i => ?_
  rw [eucDist, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [sq]
  exact h

theorem abs_le_sqrt_vecNormSq (v : Vec d) (i : Fin d) : |v i| ≤ √(vecNormSq v) := by
  have h := norm_le_eucDist v 0
  rw [sub_zero, eucDist, sub_zero] at h
  exact (norm_le_pi_norm v i).trans h

theorem norm_le_one_of_vecNormSq {t : Vec d} (ht : vecNormSq t ≤ 1) : ‖t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  refine (abs_le_sqrt_vecNormSq t i).trans ?_
  exact Real.sqrt_le_one.2 ht

theorem norm_le_half_of_mem {y : Vec d} (hy : y ∈ closedCell d) : ‖y‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 hy

theorem convex_closedCell : Convex ℝ (closedCell d) := by
  have h : closedCell d = Metric.closedBall (0 : Vec d) (1 / 2) := by
    ext y
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    rfl
  rw [h]
  exact convex_closedBall _ _

theorem zero_mem_closedCell : (0 : Vec d) ∈ closedCell d := fun i => by norm_num

theorem norm_clm_le_of_single (T : Vec d →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |T (Pi.single i 1)| ≤ M) : ‖T‖ ≤ d * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg d.cast_nonneg hM) fun v => ?_
  have e : T v = ∑ i, v i * T (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  calc ‖T v‖ ≤ ∑ i, ‖v i * T (Pi.single i 1)‖ := e ▸ norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖v‖ * M := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = d * M * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A function whose partial derivatives are bounded by `M` on a convex set. -/
theorem abs_sub_le_of_partial {f : Vec d → ℝ} {s : Set (Vec d)} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ s, ∀ i, |fderiv ℝ f x (Pi.single i 1)| ≤ M) {a b : Vec d} (ha : a ∈ s)
    (hb : b ∈ s) : |f a - f b| ≤ d * M * ‖a - b‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hf
    (fun x hx => norm_clm_le_of_single _ hM (h x hx)) hb ha

/-! ## Functions on the isotropic scale `w` -/

theorem coordDeriv_smul_one (w : ℝ) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv (w • 1) j f x = w ^ k * iteratedFDeriv ℝ k f x fun i => Pi.single (j i) 1 := by
  have e : (fun u : Vec d => f (x + (w • (1 : Mat d)) *ᵥ u)) =
      (fun y => f (x + y)) ∘ (w • ContinuousLinearMap.id ℝ (Vec d)) := by
    funext u
    simp [smul_mulVec]
  have hg : ContDiff ℝ ∞ fun y => f (x + y) := hf.comp (contDiff_const.add contDiff_id)
  rw [coordDeriv, e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _
    (mod_cast le_top), iteratedFDeriv_comp_add_left, map_zero, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ k f x (fun i => w • Pi.single (j i) (1 : ℝ)) = _
  rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_smul_univ]
  simp

section Smooth

variable {w Θ : ℝ} {θ : Vec d → ℝ}

theorem abs_le_of_isSmoothAt (h : IsSmoothAt w Θ θ) (x : Vec d) : |θ x| ≤ Θ := by
  have h0 := h.deriv_le 0 (by norm_num) Fin.elim0 x
  rwa [coordDeriv_smul_one w _ h.contDiff, pow_zero, one_mul, iteratedFDeriv_zero_apply] at h0

theorem abs_partial_le (h : IsSmoothAt w Θ θ) (hw : 0 < w) (x : Vec d) (i : Fin d) :
    |fderiv ℝ θ x (Pi.single i 1)| ≤ Θ / w := by
  have h1 := h.deriv_le 1 (by norm_num) (fun _ => i) x
  rw [coordDeriv_smul_one w _ h.contDiff, pow_one, iteratedFDeriv_one_apply, abs_mul,
    abs_of_pos hw] at h1
  rw [le_div_iff₀' hw]
  exact h1

theorem contDiff_partial (hθ : ContDiff ℝ ∞ θ) (i : Fin d) :
    ContDiff ℝ ∞ fun y => fderiv ℝ θ y (Pi.single i 1) :=
  (hθ.fderiv_right (mod_cast le_rfl)).clm_apply contDiff_const

theorem abs_partial2_le (h : IsSmoothAt w Θ θ) (hw : 0 < w) (x : Vec d) (i j : Fin d) :
    |fderiv ℝ (fun y => fderiv ℝ θ y (Pi.single i 1)) x (Pi.single j 1)| ≤ Θ / w ^ 2 := by
  have h2 := h.deriv_le 2 le_rfl ![j, i] x
  rw [coordDeriv_smul_one w _ h.contDiff, iteratedFDeriv_two_apply, abs_mul,
    abs_of_pos (pow_pos hw 2)] at h2
  have e : fderiv ℝ (fun y => fderiv ℝ θ y (Pi.single i 1)) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ θ) x (Pi.single j 1) (Pi.single i 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ θ) x :=
      ((h.contDiff.fderiv_right (m := ∞) (mod_cast le_rfl)).differentiable (by simp)) x
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, le_div_iff₀' (pow_pos hw 2)]
  simpa using h2

end Smooth

/-! ## The mean with a bump -/

theorem norm_le_one_of_bump {ρ : Vec d → ℝ} (hρ : IsBump ρ) {t : Vec d} (ht : ρ t ≠ 0) :
    vecNormSq t ≤ 1 := by
  obtain ⟨v, hv, e⟩ := hρ.support (subset_tsupport _ ht)
  rw [zero_add, one_mulVec] at e
  exact e ▸ hv.le

theorem hasCompactSupport_of_bump {χ : Vec d → ℝ} (hχ : IsBump χ) : HasCompactSupport χ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) 1)
    fun t ht => ?_
  rw [mem_closedBall_zero_iff]
  exact norm_le_one_of_vecNormSq (norm_le_one_of_bump hχ ht)

theorem integrable_of_bump {χ : Vec d → ℝ} (hχ : IsBump χ) : Integrable χ :=
  hχ.contDiff.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_bump hχ)

theorem kernelMean_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : Vec d → ℝ)
    (g : Vec d → V) (x : Vec d) : kernelMean ρ 1 g x = ∫ t, ρ t • g (x - t) := by
  rw [kernelMean]
  simp only [det_one, inv_one, one_mul, one_mulVec]
  rw [← integral_sub_left_eq_self (fun y => ρ (x - y) • g y) volume x]
  exact integral_congr_ae (ae_of_all _ fun t => by simp)

theorem integrable_bump_mul {ρ g : Vec d → ℝ} (hρ : IsBump ρ) (hg : Continuous g) (x : Vec d) :
    Integrable fun t => ρ t * g (x - t) := by
  refine (hρ.contDiff.continuous.mul (hg.comp (continuous_const.sub continuous_id'))
    ).integrable_of_hasCompactSupport ?_
  exact (hasCompactSupport_of_bump hρ).mul_right

/-- A mean stays within `M` of `c` if the function does on the unit ball around the point. -/
theorem abs_mean_sub_le {ρ g : Vec d → ℝ} (hρ : IsBump ρ) (hg : Continuous g) {x : Vec d}
    {c M : ℝ} (h : ∀ t : Vec d, vecNormSq t ≤ 1 → |g (x - t) - c| ≤ M) :
    |kernelMean ρ 1 g x - c| ≤ M := by
  have e : kernelMean ρ 1 g x - c = ∫ t, ρ t * (g (x - t) - c) := by
    simp only [mul_sub]
    rw [integral_sub (integrable_bump_mul hρ hg x) ((integrable_of_bump hρ).mul_const c),
      integral_mul_const, hρ.integral, one_mul, kernelMean_one]
    rfl
  rw [e, ← Real.norm_eq_abs]
  have h1 : ∫ t, ρ t * M = M := by rw [integral_mul_const, hρ.integral, one_mul]
  refine (norm_integral_le_of_norm_le ((integrable_of_bump hρ).mul_const M)
    (ae_of_all _ fun t => ?_)).trans_eq h1
  rw [norm_mul, Real.norm_of_nonneg (hρ.nonneg t)]
  rcases eq_or_ne (ρ t) 0 with h0 | h0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h t (norm_le_one_of_bump hρ h0)) (hρ.nonneg t)

/-- The derivative passes through the mean, if the function and its derivative are bounded. -/
theorem hasFDerivAt_mean {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ) {B' : ℝ}
    (hB' : ∀ x, ‖fderiv ℝ θ x‖ ≤ B') (x : Vec d) :
    HasFDerivAt (kernelMean ρ 1 θ) (∫ t, ρ t • fderiv ℝ θ (x - t)) x := by
  have hd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hf' : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  have e : kernelMean ρ 1 θ = fun y => ∫ t, ρ t • θ (y - t) := funext (kernelMean_one ρ θ)
  rw [e]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun t => ρ t * B')
    (F' := fun y t => ρ t • fderiv ℝ θ (y - t)) (s := Set.univ) Filter.univ_mem
    (.of_forall fun y => ?_) (integrable_bump_mul hρ hθ.continuous x) ?_
    (ae_of_all _ fun t y _ => ?_) ((integrable_of_bump hρ).mul_const B')
    (ae_of_all _ fun t y _ => ?_)
  · exact (hρ.contDiff.continuous.smul (hθ.continuous.comp
      (continuous_const.sub continuous_id'))).aestronglyMeasurable
  · exact (hρ.contDiff.continuous.smul (hf'.comp
      (continuous_const.sub continuous_id'))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (hρ.nonneg t)]
    exact mul_le_mul_of_nonneg_left (hB' _) (hρ.nonneg t)
  · exact ((hd (y - t)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const t)).const_smul (ρ t)

theorem fderiv_mean_single {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ) {B' : ℝ}
    (hB' : ∀ x, ‖fderiv ℝ θ x‖ ≤ B') (x : Vec d) (i : Fin d) :
    fderiv ℝ (kernelMean ρ 1 θ) x (Pi.single i 1) =
      kernelMean ρ 1 (fun y => fderiv ℝ θ y (Pi.single i 1)) x := by
  have hf' : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  have hint : Integrable fun t => ρ t • fderiv ℝ θ (x - t) :=
    (hρ.contDiff.continuous.smul (hf'.comp (continuous_const.sub continuous_id'))
      ).integrable_of_hasCompactSupport (hasCompactSupport_of_bump hρ).smul_right
  rw [(hasFDerivAt_mean hρ hθ hB' x).fderiv, ContinuousLinearMap.integral_apply hint,
    kernelMean_one]
  rfl

/-! ### The bounds of `θ̄` -/

section Bar

variable {w Θ : ℝ} {θ ρ : Vec d → ℝ}

theorem norm_fderiv_le_of_isSmoothAt (h : IsSmoothAt w Θ θ) (hw : 0 < w) (hΘ : 0 ≤ Θ)
    (x : Vec d) : ‖fderiv ℝ θ x‖ ≤ d * (Θ / w) :=
  norm_clm_le_of_single _ (div_nonneg hΘ hw.le) (abs_partial_le h hw x)

theorem abs_bar_le (h : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (x : Vec d) :
    |kernelMean ρ 1 θ x| ≤ Θ := by
  have := abs_mean_sub_le hρ h.contDiff.continuous (x := x) (c := 0) (M := Θ) fun t _ => by
    rw [sub_zero]; exact abs_le_of_isSmoothAt h _
  rwa [sub_zero] at this

theorem differentiable_bar (h : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (hw : 0 < w) (hΘ : 0 ≤ Θ) :
    Differentiable ℝ (kernelMean ρ 1 θ) := fun x =>
  (hasFDerivAt_mean hρ h.contDiff (norm_fderiv_le_of_isSmoothAt h hw hΘ) x).differentiableAt

theorem abs_partial_bar_le (h : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (hw : 0 < w) (hΘ : 0 ≤ Θ)
    (x : Vec d) (i : Fin d) : |fderiv ℝ (kernelMean ρ 1 θ) x (Pi.single i 1)| ≤ Θ / w := by
  rw [fderiv_mean_single hρ h.contDiff (norm_fderiv_le_of_isSmoothAt h hw hΘ)]
  have := abs_mean_sub_le hρ (contDiff_partial h.contDiff i).continuous (x := x) (c := 0)
    (M := Θ / w) fun t _ => by rw [sub_zero]; exact abs_partial_le h hw _ _
  rwa [sub_zero] at this

theorem norm_shift_le {y t : Vec d} (hy : y ∈ closedCell d) (ht : vecNormSq t ≤ 1)
    (z : Vec d) : ‖z + y - t - z‖ ≤ 3 / 2 := by
  rw [show z + y - t - z = y - t by abel]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_le_half_of_mem hy, norm_le_one_of_vecNormSq ht]

theorem abs_bar_sub_le (h : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (hw : 0 < w) (hΘ : 0 ≤ Θ)
    (z : Vec d) {y : Vec d} (hy : y ∈ closedCell d) :
    |kernelMean ρ 1 θ (z + y) - θ z| ≤ 3 / 2 * d * (Θ / w) := by
  have h0 : 0 ≤ Θ / w := div_nonneg hΘ hw.le
  refine abs_mean_sub_le hρ h.contDiff.continuous fun t ht => ?_
  refine (abs_sub_le_of_partial convex_univ (fun x _ => h.contDiff.differentiable (by simp) x) h0
    (fun x _ => abs_partial_le h hw x) (Set.mem_univ _) (Set.mem_univ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_shift_le hy ht z)
    (mul_nonneg d.cast_nonneg h0)).trans_eq (by ring)

theorem abs_partial_bar_sub_le (h : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (hw : 0 < w) (hΘ : 0 ≤ Θ)
    (z : Vec d) {y : Vec d} (hy : y ∈ closedCell d) (i : Fin d) :
    |fderiv ℝ (kernelMean ρ 1 θ) (z + y) (Pi.single i 1) - fderiv ℝ θ z (Pi.single i 1)| ≤
      3 / 2 * d * (Θ / w ^ 2) := by
  have h0 : 0 ≤ Θ / w ^ 2 := div_nonneg hΘ (sq_nonneg _)
  rw [fderiv_mean_single hρ h.contDiff (norm_fderiv_le_of_isSmoothAt h hw hΘ)]
  refine abs_mean_sub_le hρ (contDiff_partial h.contDiff i).continuous fun t ht => ?_
  refine (abs_sub_le_of_partial convex_univ
    (fun x _ => (contDiff_partial h.contDiff i).differentiable (by simp) x) h0
    (fun x _ j => abs_partial2_le h hw x i j) (Set.mem_univ (z + y - t))
    (Set.mem_univ z)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_shift_le hy ht z)
    (mul_nonneg d.cast_nonneg h0)).trans_eq (by ring)

end Bar

/-! ## Means of length matrices -/

/-- The mean of a locally integrable function with a smooth kernel is smooth. -/
theorem contDiff_mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.det ≠ 0) {g : Vec d → V}
    (hg : LocallyIntegrable g) : ContDiff ℝ ∞ (kernelMean χ L g) := by
  set k : Vec d → ℝ := fun v => L.det⁻¹ * χ (L⁻¹ *ᵥ v) with hk
  have e : kernelMean χ L g = k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
    funext x
    rw [convolution_lsmul_swap]
    rfl
  have hks : ContDiff ℝ ∞ k :=
    contDiff_const.mul (hχ.contDiff.comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' L⁻¹)).contDiff)
  have hkc : HasCompactSupport k := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hasCompactSupport_of_bump hχ).isCompact.image
        (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' L))) fun v hv => ?_
    refine ⟨L⁻¹ *ᵥ v, subset_tsupport _ fun h0 => hv ?_, ?_⟩
    · simp [hk, h0]
    · rw [toLin'_apply, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL), one_mulVec]
  rw [e]
  exact hkc.contDiff_convolution_left _ hks hg

/-! ## The potential -/

theorem continuous_cornerInterp (f : (Fin d → ℤ) → ℝ) : Continuous (cornerInterp f) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨z, hz⟩ := Interp.exists_mem_closedCell y₀
  set S := Finset.Icc (z - 1) (z + 2) with hS
  have e : ∀ᶠ y in nhds y₀, cornerInterp f y = ∑ q ∈ S, Interp.weight y q * f q := by
    filter_upwards [Metric.ball_mem_nhds y₀ (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    refine (tsum_eq_sum fun q hq => ?_)
    have h : ∃ i, q i < z i - 1 ∨ z i + 2 < q i := by
      by_contra hc
      push Not at hc
      exact hq (Finset.mem_Icc.2 ⟨fun i => by simpa using (hc i).1, fun i => by
        simpa using (hc i).2⟩)
    obtain ⟨i, hi⟩ := h
    have h1 := abs_le.1 (hz i)
    have h2 : |y i - y₀ i| < 1 / 2 := by
      rw [← Real.norm_eq_abs, ← Pi.sub_apply]
      exact (norm_le_pi_norm _ i).trans_lt (mem_ball_iff_norm.1 hy)
    rw [abs_lt] at h2
    simp only [Pi.sub_apply, intVec] at h1
    have h3 : 1 ≤ |y i - (q i - 1 / 2)| := by
      rcases hi with hi | hi
      · have : (q i : ℝ) ≤ z i - 2 := by exact_mod_cast (by omega : q i ≤ z i - 2)
        exact le_trans (by linarith) (le_abs_self _)
      · have : (z i : ℝ) + 3 ≤ q i := by exact_mod_cast (by omega : z i + 3 ≤ q i)
        exact le_trans (by linarith) (neg_le_abs _)
    have h0 : Interp.weight y q = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left (by linarith))
    change Interp.weight y q * f q = 0
    rw [h0, zero_mul]
  refine (Continuous.continuousAt ?_).congr (Filter.EventuallyEq.symm e)
  refine continuous_finsetSum _ fun q _ => Continuous.mul ?_ continuous_const
  unfold Interp.weight
  fun_prop

theorem continuous_potential (a : Vec d) (v : Contact d n → ℝ) : Continuous (potential a v) :=
  continuous_cornerInterp _

end HDHC.K9
