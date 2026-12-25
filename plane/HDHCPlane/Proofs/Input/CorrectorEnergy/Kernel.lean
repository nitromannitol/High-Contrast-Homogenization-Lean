import HDHCPlane.Proofs.Input.CorrectorEnergy.Norms
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The smoothing kernel of `l:energy`

Helper of `CorrectorEnergy.Stmt`. The text compares the means `m_q` of `φ_e` against tent functions
on adjacent squares. Here `m(z) = ∫ φ_e k_s(· - z)` for one smooth kernel `k_s` of width `s`, and
`m(z) - m(0)` is bounded by the weak estimate applied to the translates of `k_s` themselves, along
the segment from `0` to `z`: no chain of squares is needed.
-/

open MeasureTheory Metric

namespace HDHC.Plane.P5

/-- A smooth probability density in the square of side one, bounded with its derivative. -/
structure Kernel where
  ω : Vec 2 → ℝ
  M : ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) ω
  nonneg : ∀ x, 0 ≤ ω x
  le : ∀ x, ω x ≤ M
  fderiv_le : ∀ x, ‖fderiv ℝ ω x‖ ≤ M
  integral : ∫ x, ω x = 1
  support : tsupport ω ⊆ closedBall 0 (1 / 4)
  one_le : 1 ≤ M

theorem nonempty_kernel : Nonempty Kernel := by
  let f : ContDiffBump (0 : Vec 2) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) (f.normed volume) := f.contDiff_normed
  have hc : HasCompactSupport (f.normed volume) := f.hasCompactSupport_normed
  obtain ⟨M₁, h1⟩ := hs.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, h2⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  refine ⟨⟨f.normed volume, max 1 (max M₁ M₂), hs, f.nonneg_normed, fun x => ?_, fun x => ?_,
    f.integral_normed, ?_, le_max_left _ _⟩⟩
  · exact (le_abs_self _).trans ((h1 x).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (h2 x).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [f.tsupport_normed_eq]

namespace Kernel

variable (K : Kernel) {s : ℝ}

/-- The kernel of width `s` at `z`, `y ↦ s⁻² ω((y - z) / s)`. -/
noncomputable def at_ (s : ℝ) (z y : Vec 2) : ℝ := (s ^ 2)⁻¹ * K.ω (s⁻¹ • (y - z))

theorem contDiff_at (s : ℝ) (z : Vec 2) : ContDiff ℝ (⊤ : ℕ∞) (K.at_ s z) :=
  contDiff_const.mul (K.smooth.comp ((contDiff_id.sub contDiff_const).const_smul _))

theorem at_nonneg (s : ℝ) (z y : Vec 2) : 0 ≤ K.at_ s z y :=
  mul_nonneg (by positivity) (K.nonneg _)

theorem at_le (s : ℝ) (z y : Vec 2) : K.at_ s z y ≤ K.M / s ^ 2 := by
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (K.le _) (by positivity)

theorem tsupport_at (hs : 0 < s) (z : Vec 2) :
    tsupport (K.at_ s z) ⊆ closedBall z (s / 4) := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  have h : s⁻¹ • (y - z) ∈ tsupport K.ω := by
    refine subset_tsupport _ fun h0 => hy ?_
    simp [at_, h0]
  have h1 := K.support h
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
    inv_mul_le_iff₀ hs] at h1
  rw [mem_closedBall_iff_norm]
  linarith

theorem closedBall_subset_cube (hs : 0 < s) (z : Vec 2) :
    closedBall z (s / 4) ⊆ (⟨z, s⟩ : Cube 2).toSet := by
  intro y hy i
  have h : ‖y i - z i‖ ≤ s / 4 := (norm_le_pi_norm (y - z) i).trans (mem_closedBall_iff_norm.1 hy)
  rw [Real.norm_eq_abs, abs_le] at h
  change z i - s / 2 < y i ∧ y i < z i + s / 2
  constructor <;> linarith [h.1, h.2]

theorem at_eq_zero (hs : 0 < s) {z y : Vec 2} (hy : y ∉ (⟨z, s⟩ : Cube 2).toSet) :
    K.at_ s z y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h =>
    hy (closedBall_subset_cube hs z (K.tsupport_at hs z h))

theorem hasCompactSupport_at (hs : 0 < s) (z : Vec 2) : HasCompactSupport (K.at_ s z) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall z (s / 4)) (isClosed_tsupport _)
    (K.tsupport_at hs z)

theorem isLocalTest_at (hs : 0 < s) {z : Vec 2} {U : Set (Vec 2)}
    (hU : (⟨z, s⟩ : Cube 2).toSet ⊆ U) : IsLocalTest U (K.at_ s z) :=
  ⟨K.contDiff_at s z, K.hasCompactSupport_at hs z,
    (K.tsupport_at hs z).trans ((closedBall_subset_cube hs z).trans hU)⟩

theorem fderiv_at (s : ℝ) (z y v : Vec 2) :
    fderiv ℝ (K.at_ s z) y v = (s ^ 2)⁻¹ * (s⁻¹ * fderiv ℝ K.ω (s⁻¹ • (y - z)) v) := by
  have h1 : HasFDerivAt (fun y : Vec 2 => s⁻¹ • (y - z))
      (s⁻¹ • ContinuousLinearMap.id ℝ (Vec 2)) y :=
    ((hasFDerivAt_id y).sub_const z).const_smul s⁻¹
  have h2 := ((K.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y h1).const_mul
    ((s ^ 2)⁻¹)
  have h3 : HasFDerivAt (K.at_ s z) ((s ^ 2)⁻¹ •
      (fderiv ℝ K.ω (s⁻¹ • (y - z))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Vec 2))) y := h2
  rw [h3.fderiv]
  simp

theorem abs_fderiv_at_le (hs : 0 < s) (z y v : Vec 2) :
    |fderiv ℝ (K.at_ s z) y v| ≤ K.M / s ^ 3 * ‖v‖ := by
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  have h : |fderiv ℝ K.ω (s⁻¹ • (y - z)) v| ≤ K.M * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (K.fderiv_le _) (norm_nonneg _))
  rw [fderiv_at, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s ^ 2)⁻¹),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem fderiv_at_eq_zero (hs : 0 < s) {z y : Vec 2} (hy : y ∉ (⟨z, s⟩ : Cube 2).toSet) :
    fderiv ℝ (K.at_ s z) y = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h =>
    hy (closedBall_subset_cube hs z (K.tsupport_at hs z h))

theorem integral_at (hs : 0 < s) (z : Vec 2) : ∫ y, K.at_ s z y = 1 := by
  simp only [at_]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => K.ω (s⁻¹ • y)) z,
    Measure.integral_comp_inv_smul_of_nonneg volume K.ω hs.le, K.integral, smul_eq_mul, mul_one,
    Module.finrank_fin_fun, inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]

/-! ## The norms of the kernel -/

/-- An integral of a function that is at most `B` and vanishes off a square of side `s`. -/
theorem setIntegral_le_of_cube (hs : 0 ≤ s) {z : Vec 2} {U : Set (Vec 2)} {F : Vec 2 → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ y, 0 ≤ F y) (hle : ∀ y, F y ≤ B)
    (hz : ∀ y ∉ (⟨z, s⟩ : Cube 2).toSet, F y = 0) : ∫ y in U, F y ≤ B * s ^ 2 := by
  have h1 : ∫ y in U, F y ≤ ∫ y in U, (⟨z, s⟩ : Cube 2).toSet.indicator (fun _ => B) y := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall h0) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact ((integrableOn_const (Cube.volume_ne_top _)).integrable_indicator
        (Cube.measurableSet _)).restrict
    · by_cases hy : y ∈ (⟨z, s⟩ : Cube 2).toSet
      · simpa [Set.indicator_of_mem hy] using hle y
      · simp [Set.indicator_of_notMem hy, hz y hy]
  refine h1.trans ?_
  rw [setIntegral_indicator (Cube.measurableSet _), setIntegral_const, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h2 : (volume (⟨z, s⟩ : Cube 2).toSet).toReal = s ^ 2 := by
    rw [Cube.volume_toSet, ENNReal.toReal_pow]
    exact congrArg (· ^ 2) (ENNReal.toReal_ofReal hs)
  rw [← h2]
  exact ENNReal.toReal_mono (Cube.volume_ne_top _) (measure_mono Set.inter_subset_right)

theorem intNorm_at_le (hs : 0 < s) (z : Vec 2) (U : Set (Vec 2)) :
    intNorm U (K.at_ s z) ≤ K.M / s := by
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  refine (setIntegral_le_of_cube hs.le (z := z) (B := (K.M / s ^ 2) ^ 2) (sq_nonneg _)
    (fun _ => sq_nonneg _) (fun y => ?_) (fun y hy => ?_)).trans (le_of_eq ?_)
  · exact pow_le_pow_left₀ (K.at_nonneg _ _ _) (K.at_le _ _ _) 2
  · rw [K.at_eq_zero hs hy, zero_pow two_ne_zero]
  · field_simp

theorem intNormVec_at_le (hs : 0 < s) (z : Vec 2) (U : Set (Vec 2)) :
    intNormVec U (fun y i => fderiv ℝ (K.at_ s z) y (Pi.single i 1)) ≤ 2 * (K.M / s ^ 2) := by
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h1 : ∀ y (i : Fin 2), (fderiv ℝ (K.at_ s z) y (Pi.single i 1)) ^ 2 ≤
      (K.M / s ^ 3) ^ 2 := by
    intro y i
    have h := K.abs_fderiv_at_le hs z y (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one] at h
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  refine (setIntegral_le_of_cube hs.le (z := z) (B := 2 * (K.M / s ^ 3) ^ 2) (by positivity)
    (fun _ => vecNormSq_nonneg _) (fun y => ?_) (fun y hy => ?_)).trans ?_
  · have h0 := h1 y 0
    have h2 := h1 y 1
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, ← sq]
    linarith
  · rw [K.fderiv_at_eq_zero hs hy]
    simp [vecNormSq, vecDot]
  · have e : 2 * (K.M / s ^ 3) ^ 2 * s ^ 2 = 2 * (K.M / s ^ 2) ^ 2 := by
      field_simp
    rw [e, mul_pow]
    nlinarith [sq_nonneg (K.M / s ^ 2)]

/-! ## The smoothed function -/

/-- `t ↦ ∫_U f k_s(· - t v)` has the derivative `∫_U (v · ∇f) k_s(· - t v)`, as long as the square
of side `s` about `t v` lies in `U`. -/
theorem hasDerivAt_smooth (hs : 0 < s) {U : Set (Vec 2)} (hfin : volume U ≠ ⊤)
    (f : H1Function U) (v : Vec 2) (t : ℝ) (ht : (⟨t • v, s⟩ : Cube 2).toSet ⊆ U) :
    HasDerivAt (fun τ : ℝ => ∫ y in U, f.toFun y * K.at_ s (τ • v) y)
      (∫ y in U, K.at_ s (t • v) y * vecDot v (f.grad y)) t := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hfin
  have hf : Integrable f.toFun (volume.restrict U) := f.memL2.integrable one_le_two
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  set F' : ℝ → Vec 2 → ℝ := fun τ y => f.toFun y * -(fderiv ℝ (K.at_ s (τ • v)) y v) with hF'
  have hcont : ∀ τ : ℝ, Continuous (K.at_ s (τ • v)) := fun τ => (K.contDiff_at s _).continuous
  have hdcont : ∀ τ : ℝ, Continuous fun y => fderiv ℝ (K.at_ s (τ • v)) y v := fun τ =>
    ((K.contDiff_at s _).continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ (y : Vec 2) (τ : ℝ), HasDerivAt (fun τ : ℝ => K.at_ s (τ • v) y)
      (-(fderiv ℝ (K.at_ s (τ • v)) y v)) τ := by
    intro y τ
    have h1 : HasDerivAt (fun τ : ℝ => s⁻¹ • (y - τ • v)) (s⁻¹ • -v) τ := by
      refine hasDerivAt_pi.2 fun i => ?_
      have h := (((hasDerivAt_id τ).mul_const (v i)).const_sub (y i)).const_mul s⁻¹
      simpa using h
    have h2 := (((K.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := s⁻¹ • (y - τ • v))).comp_hasDerivAt τ h1).const_mul ((s ^ 2)⁻¹)
    refine h2.congr_deriv ?_
    rw [fderiv_at]
    simp
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict U)
    (F := fun τ y => f.toFun y * K.at_ s (τ • v) y) (F' := F') (x₀ := t)
    (bound := fun y => ‖f.toFun y‖ * (K.M / s ^ 3 * ‖v‖)) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun τ => hf.aestronglyMeasurable.mul
      (hcont τ).aestronglyMeasurable)
    (hf.mul_bdd (c := K.M / s ^ 2) (hcont t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (K.at_nonneg _ _ _)]
        exact K.at_le _ _ _))
    (hf.aestronglyMeasurable.mul (hdcont t).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y τ _ => by
      rw [hF']
      simp only [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (K.abs_fderiv_at_le hs _ _ _) (norm_nonneg _))
    (hf.norm.mul_const _)
    (Filter.Eventually.of_forall fun y τ _ => (hderiv y τ).const_mul _)
  refine h.2.congr_deriv ?_
  -- integration by parts
  have htest := K.isLocalTest_at hs ht
  have hpart : ∀ i : Fin 2,
      ∫ y in U, f.toFun y * fderiv ℝ (K.at_ s (t • v)) y (Pi.single i 1) =
        -∫ y in U, f.grad y i * K.at_ s (t • v) y := fun i =>
    f.hasWeakGradient i _ htest.contDiff htest.hasCompactSupport htest.tsupport_subset
  have hi1 : ∀ i : Fin 2, Integrable
      (fun y => f.toFun y * fderiv ℝ (K.at_ s (t • v)) y (Pi.single i 1))
      (volume.restrict U) := fun i =>
    hf.mul_bdd (c := K.M / s ^ 3 * ‖(Pi.single i 1 : Vec 2)‖)
      (((K.contDiff_at s _).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => K.abs_fderiv_at_le hs _ _ _)
  have hi2 : ∀ i : Fin 2, Integrable (fun y => f.grad y i * K.at_ s (t • v) y)
      (volume.restrict U) := fun i =>
    ((f.gradMemL2 i).integrable one_le_two).mul_bdd (c := K.M / s ^ 2)
      (hcont t).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (K.at_nonneg _ _ _)]
        exact K.at_le _ _ _)
  have hv : v = v 0 • (Pi.single 0 1 : Vec 2) + v 1 • (Pi.single 1 1 : Vec 2) := by
    funext i
    fin_cases i <;> simp
  have e1 : F' t = fun y =>
      -(v 0 * (f.toFun y * fderiv ℝ (K.at_ s (t • v)) y (Pi.single 0 1))) +
        -(v 1 * (f.toFun y * fderiv ℝ (K.at_ s (t • v)) y (Pi.single 1 1))) := by
    funext y
    have e : fderiv ℝ (K.at_ s (t • v)) y v =
        v 0 * fderiv ℝ (K.at_ s (t • v)) y (Pi.single 0 1) +
          v 1 * fderiv ℝ (K.at_ s (t • v)) y (Pi.single 1 1) := by
      conv_lhs => arg 2; rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hF']
    simp only
    rw [e]
    ring
  have e2 : (fun y => K.at_ s (t • v) y * vecDot v (f.grad y)) = fun y =>
      v 0 * (f.grad y 0 * K.at_ s (t • v) y) + v 1 * (f.grad y 1 * K.at_ s (t • v) y) := by
    funext y
    simp only [vecDot, Fin.sum_univ_two]
    ring
  rw [e1, e2, integral_add ((hi1 0).const_mul _).fun_neg ((hi1 1).const_mul _).fun_neg,
    integral_add ((hi2 0).const_mul _) ((hi2 1).const_mul _), integral_neg, integral_neg,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hpart 0,
    hpart 1]
  ring

end Kernel

end HDHC.Plane.P5
