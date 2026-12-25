module

public import HDHC.Defs.Coefficient
public import HDHC.Defs.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Fourier series of period two for functions near the origin

Helper of `GeneralLoads.Stmt`. For a continuous function `f` on `ℝ^d` that vanishes outside the cube
of half-width `3/8`, the coefficients are `a_n = 2^{-d} ∫ f cos(π n·ξ)`, `b_n = 2^{-d} ∫ f sin(π
n·ξ)`. We give Parseval's identity, the inversion formula under absolute summability, and
integration by parts in one direction.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.LoadK6

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-- The phase `π n·ξ`. -/
noncomputable def phase (n : Fin d → ℤ) (ξ : Vec d) : ℝ := Real.pi * vecDot (intVec n) ξ

/-- `cos(π n·ξ)` for `true` and `sin(π n·ξ)` for `false`. -/
noncomputable def trig (i : Bool) (n : Fin d → ℤ) (ξ : Vec d) : ℝ :=
  if i then Real.cos (phase n ξ) else Real.sin (phase n ξ)

/-- The Fourier coefficient `2^{-d} ∫ f · trig`. -/
noncomputable def fourierCoef (f : Vec d → ℝ) (i : Bool) (n : Fin d → ℤ) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ * ∫ ξ, f ξ * trig i n ξ

theorem contDiff_phase (n : Fin d → ℤ) : ContDiff ℝ ∞ (phase n) := by
  unfold phase vecDot
  exact contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))

theorem contDiff_trig (i : Bool) (n : Fin d → ℤ) : ContDiff ℝ ∞ (trig i n) := by
  cases i
  · exact Real.contDiff_sin.comp (contDiff_phase n)
  · exact Real.contDiff_cos.comp (contDiff_phase n)

theorem continuous_trig (i : Bool) (n : Fin d → ℤ) : Continuous (trig i n) :=
  (contDiff_trig i n).continuous

theorem abs_trig_le (i : Bool) (n : Fin d → ℤ) (ξ : Vec d) : |trig i n ξ| ≤ 1 := by
  cases i
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- The functions of this file: continuous and zero outside the cube of half-width `3/8`. -/
structure IsNear (f : Vec d → ℝ) : Prop where
  continuous : Continuous f
  norm_le : ∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ 3 / 8

namespace IsNear

variable {f g : Vec d → ℝ}

theorem eq_zero (hf : IsNear f) {ξ : Vec d} (h : 3 / 8 < ‖ξ‖) : f ξ = 0 := by
  by_contra hne
  exact (hf.norm_le ξ hne).not_gt h

theorem hasCompactSupport (hf : IsNear f) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (3 / 8)) fun ξ hξ =>
    hf.eq_zero (by simpa using hξ)

theorem integrable_mul (hf : IsNear f) (hg : Continuous g) :
    Integrable fun ξ => f ξ * g ξ :=
  (hf.continuous.mul hg).integrable_of_hasCompactSupport hf.hasCompactSupport.mul_right

theorem integrable (hf : IsNear f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport

theorem integrable_sq (hf : IsNear f) : Integrable fun ξ => f ξ ^ 2 := by
  simpa only [sq] using hf.integrable_mul hf.continuous

theorem add (hf : IsNear f) (hg : IsNear g) (t : ℝ) : IsNear fun ξ => f ξ + t * g ξ where
  continuous := hf.continuous.add (hg.continuous.const_mul t)
  norm_le ξ h := by
    by_contra hc
    rw [not_le] at hc
    exact h (by rw [hf.eq_zero hc, hg.eq_zero hc, mul_zero, add_zero])

end IsNear

theorem fourierCoef_add {f g : Vec d → ℝ} (hf : IsNear f) (hg : IsNear g) (t : ℝ) (i : Bool)
    (n : Fin d → ℤ) :
    fourierCoef (fun ξ => f ξ + t * g ξ) i n = fourierCoef f i n + t * fourierCoef g i n := by
  have h1 := hf.integrable_mul (continuous_trig i n)
  have h2 := (hg.integrable_mul (continuous_trig i n)).const_mul t
  unfold fourierCoef
  simp only [add_mul, mul_assoc]
  rw [integral_add h1 h2, integral_const_mul]
  ring

theorem abs_fourierCoef_le {f : Vec d → ℝ} (hf : IsNear f) (i : Bool) (n : Fin d → ℤ) :
    |fourierCoef f i n| ≤ ((2 : ℝ) ^ d)⁻¹ * ∫ ξ, |f ξ| := by
  unfold fourierCoef
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hf.integrable_mul (continuous_trig i n)).abs hf.integrable.abs fun ξ => ?_)
  dsimp only
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_trig_le _ _ _)

/-! ## The torus -/

/-- The periodization with period two. -/
private noncomputable def periodize (f : Vec d → ℝ) (ξ : Vec d) : ℝ :=
  ∑' m : Fin d → ℤ, f (ξ + (2 : ℝ) • intVec m)

private theorem periodize_add {f : Vec d → ℝ} (ξ : Vec d) (m₀ : Fin d → ℤ) :
    periodize f (ξ + (2 : ℝ) • intVec m₀) = periodize f ξ := by
  unfold periodize
  rw [← (Equiv.addLeft m₀).tsum_eq fun m => f (ξ + (2 : ℝ) • intVec m)]
  refine tsum_congr fun m => ?_
  congr 1
  funext i
  simp [intVec]
  ring

private theorem continuous_periodize {f : Vec d → ℝ} (hf : IsNear f) :
    Continuous (periodize f) := by
  refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
  set R : ℤ := ⌈‖ξ₀‖ + 2⌉ with hR
  set T : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-R) R with hT
  have h : ∀ ξ ∈ Metric.ball ξ₀ 1, periodize f ξ = ∑ m ∈ T, f (ξ + (2 : ℝ) • intVec m) := by
    intro ξ hξ
    refine tsum_eq_sum fun m hm => ?_
    by_contra hne
    refine hm (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_))
    have h1 := (norm_le_pi_norm _ i).trans (hf.norm_le _ hne)
    have h2 : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
      have h3 := norm_le_norm_add_norm_sub' ξ ξ₀
      rw [Metric.mem_ball, dist_eq_norm] at hξ
      linarith
    have h4 := (norm_le_pi_norm ξ i).trans h2
    rw [Real.norm_eq_abs] at h1 h4
    simp only [Pi.add_apply, Pi.smul_apply, intVec, smul_eq_mul] at h1
    have h5 : |(2 : ℝ) * m i| ≤ |ξ i + 2 * m i| + |ξ i| := by
      have := abs_sub (ξ i + 2 * m i) (ξ i)
      rwa [add_sub_cancel_left] at this
    rw [abs_mul, abs_two] at h5
    have h6 : |(m i : ℝ)| ≤ R := by
      have := Int.le_ceil (‖ξ₀‖ + 2)
      rw [← hR] at this
      linarith [norm_nonneg ξ₀]
    exact_mod_cast h6
  have hc : Continuous fun ξ => ∑ m ∈ T, f (ξ + (2 : ℝ) • intVec m) :=
    continuous_finsetSum _ fun m _ => hf.continuous.comp (continuous_id.add continuous_const)
  exact hc.continuousAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ξ₀ one_pos) h)

private theorem periodize_eq {f : Vec d → ℝ} (hf : IsNear f) {ξ : Vec d}
    (h : ∀ i, |ξ i| ≤ 1) : periodize f ξ = f ξ := by
  have h0 : ∀ m : Fin d → ℤ, m ≠ 0 → f (ξ + (2 : ℝ) • intVec m) = 0 := by
    intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
    refine hf.eq_zero (lt_of_lt_of_le ?_ (norm_le_pi_norm _ i))
    simp only [Pi.add_apply, Pi.smul_apply, intVec, smul_eq_mul, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
      exact_mod_cast Int.one_le_abs hi
    have h2 := abs_sub (ξ i + 2 * m i) (ξ i)
    rw [add_sub_cancel_left, abs_mul, abs_two] at h2
    linarith [h i]
  rw [periodize, tsum_eq_single 0 h0]
  congr 1
  funext i
  simp [intVec]

/-- The function `t ↦ f(2t)` on the torus. -/
private noncomputable def torusFun (f : Vec d → ℝ) (t : UnitAddTorus (Fin d)) : ℂ :=
  periodize f fun i => 2 * (AddCircle.equivIco 1 0 (t i) : ℝ)

private theorem torusFun_coe {f : Vec d → ℝ} (x : Vec d) :
    torusFun f (fun i => (x i : UnitAddCircle)) = periodize f ((2 : ℝ) • x) := by
  have h : ∀ i, ∃ m : ℤ,
      (AddCircle.equivIco 1 0 (x i : UnitAddCircle) : ℝ) = x i + m := by
    intro i
    refine ⟨-⌊x i⌋, ?_⟩
    rw [AddCircle.coe_equivIco_mk_apply]
    simp only [div_one, mul_one, Int.cast_neg]
    rw [Int.fract, sub_eq_add_neg]
  choose m hm using h
  rw [torusFun, ← periodize_add ((2 : ℝ) • x) m]
  congr 2
  funext i
  simp [hm, intVec]
  ring

private theorem continuous_torusFun {f : Vec d → ℝ} (hf : IsNear f) :
    Continuous (torusFun f) := by
  have hq : IsOpenQuotientMap (Pi.map fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  have : torusFun f ∘ (Pi.map fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)) =
      fun x => ((periodize f ((2 : ℝ) • x) : ℝ) : ℂ) :=
    funext fun x => torusFun_coe x
  rw [this]
  exact Complex.continuous_ofReal.comp
    ((continuous_periodize hf).comp (continuous_id.const_smul (2 : ℝ)))

/-- An integral over the torus of a function of `f(2t)` is an integral over `ℝ^d`. -/
private theorem integral_torus {f : Vec d → ℝ} (hf : IsNear f) (G : Vec d → ℂ → ℂ)
    (hG : ∀ x, G x 0 = 0) :
    ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)},
        G x (torusFun f fun i => (x i : UnitAddCircle)) =
      ((2 : ℝ) ^ d)⁻¹ • ∫ ξ : Vec d, G ((2 : ℝ)⁻¹ • ξ) (f ξ) := by
  have h1 : ∀ x ∈ {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)},
      G x (torusFun f fun i => (x i : UnitAddCircle)) = G x (f ((2 : ℝ) • x)) := by
    intro x hx
    rw [torusFun_coe, periodize_eq hf]
    intro i
    obtain ⟨h1, h2⟩ := hx i
    rw [Pi.smul_apply, smul_eq_mul, abs_le]
    exact ⟨by linarith, by linarith⟩
  have h2 : ∀ x ∉ {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)},
      G x (f ((2 : ℝ) • x)) = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    have : f ((2 : ℝ) • x) = 0 := by
      refine hf.eq_zero (lt_of_lt_of_le ?_ (norm_le_pi_norm _ i))
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, lt_abs]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hi
      rcases hi with hi | hi
      · right
        linarith
      · left
        linarith
    rw [this, Complex.ofReal_zero, hG]
  have hm : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [setIntegral_congr_fun hm h1, setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  have h3 := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun ξ => G ((2 : ℝ)⁻¹ • ξ) (f ξ)) 2
  simp only [inv_smul_smul₀ (two_ne_zero' ℝ)] at h3
  rw [h3, Module.finrank_fin_fun, abs_of_nonneg (by positivity)]

private theorem mFourier_neg_coe (n : Fin d → ℤ) (ξ : Vec d) :
    UnitAddTorus.mFourier (-n) (fun i => (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle)) =
      (trig true n ξ : ℂ) - trig false n ξ * Complex.I := by
  have h : UnitAddTorus.mFourier (-n) (fun i => (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle)) =
      Complex.exp (((-phase n ξ : ℝ) : ℂ) * Complex.I) := by
    change ∏ i, fourier ((-n) i) (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle) = _
    simp only [fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    simp only [phase, vecDot, intVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, Complex.exp_mul_I]
  push_cast
  simp only [trig, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_neg, Complex.sin_neg,
    ite_true, Bool.false_eq_true, ite_false]
  ring

private theorem mFourierCoeff_torusFun {f : Vec d → ℝ} (hf : IsNear f) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusFun f) n =
      (fourierCoef f true n : ℂ) - fourierCoef f false n * Complex.I := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral (torusFun f) n fun _ => -(1 / 2)]
  refine (integral_torus hf (fun x z =>
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • z)
    fun x => smul_zero _).trans ?_
  have h : ∀ ξ : Vec d,
      UnitAddTorus.mFourier (-n) (fun i => (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle)) • (f ξ : ℂ) =
        ((f ξ * trig true n ξ : ℝ) : ℂ) - ((f ξ * trig false n ξ : ℝ) : ℂ) * Complex.I := by
    intro ξ
    rw [mFourier_neg_coe, smul_eq_mul]
    push_cast
    ring
  have h1 : Integrable fun ξ : Vec d => ((f ξ * trig true n ξ : ℝ) : ℂ) :=
    (hf.integrable_mul (continuous_trig _ _)).ofReal
  have h2 : Integrable fun ξ : Vec d => ((f ξ * trig false n ξ : ℝ) : ℂ) * Complex.I :=
    (hf.integrable_mul (continuous_trig _ _)).ofReal.mul_const _
  simp only [h]
  rw [integral_sub h1 h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    Complex.real_smul]
  unfold fourierCoef
  push_cast
  ring

private theorem norm_sq_coeff (a b : ℝ) : ‖(a : ℂ) - b * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- **Parseval.** -/
theorem hasSum_sq_fourierCoef {f : Vec d → ℝ} (hf : IsNear f) :
    HasSum (fun n => fourierCoef f true n ^ 2 + fourierCoef f false n ^ 2)
      (((2 : ℝ) ^ d)⁻¹ * ∫ ξ, f ξ ^ 2) := by
  set G : C(UnitAddTorus (Fin d), ℂ) := ⟨torusFun f, continuous_torusFun hf⟩ with hG
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ G)
  have h1 : ∫ t, ‖(ContinuousMap.toLp 2 volume ℂ G) t‖ ^ 2 =
      ((2 : ℝ) ^ d)⁻¹ * ∫ ξ, f ξ ^ 2 := by
    have h2 : ∫ t, ‖(ContinuousMap.toLp 2 volume ℂ G) t‖ ^ 2 = ∫ t, ‖torusFun f t‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume G] with t ht
      rw [ht]
      rfl
    rw [h2, UnitAddTorus.integral_preimage (fun t => ‖torusFun f t‖ ^ 2) fun _ => -(1 / 2)]
    have h3 := integral_torus hf (fun _ z => ((‖z‖ ^ 2 : ℝ) : ℂ)) fun _ => by simp
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.real_smul] at h3
    exact_mod_cast h3
  rw [h1] at h
  have h4 : (fun n => ‖UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ G) n‖ ^ 2) =
      fun n => fourierCoef f true n ^ 2 + fourierCoef f false n ^ 2 := by
    funext n
    rw [UnitAddTorus.mFourierCoeff_toLp, show (G : UnitAddTorus (Fin d) → ℂ) = torusFun f from rfl,
      mFourierCoeff_torusFun hf, norm_sq_coeff]
  rwa [h4] at h

/-- **Inversion**, on the cube of half-width one. -/
theorem hasSum_fourier {f : Vec d → ℝ} (hf : IsNear f)
    (hs : ∀ i, Summable fun n => |fourierCoef f i n|) {ξ : Vec d} (hξ : ∀ i, |ξ i| ≤ 1) :
    HasSum (fun n => fourierCoef f true n * trig true n ξ +
      fourierCoef f false n * trig false n ξ) (f ξ) := by
  set G : C(UnitAddTorus (Fin d), ℂ) := ⟨torusFun f, continuous_torusFun hf⟩ with hG
  have hcoe : (G : UnitAddTorus (Fin d) → ℂ) = torusFun f := rfl
  have hsum : Summable (UnitAddTorus.mFourierCoeff G) := by
    refine Summable.of_norm_bounded ((hs true).add (hs false)) fun n => ?_
    rw [hcoe, mFourierCoeff_torusFun hf]
    refine (norm_sub_le _ _).trans ?_
    simp
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    fun i => (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle)
  have h1 : G (fun i => (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle)) = (f ξ : ℂ) := by
    change torusFun f _ = _
    rw [torusFun_coe, smul_inv_smul₀ (two_ne_zero' ℝ), periodize_eq hf hξ]
  rw [h1] at h
  have h2 := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h2
  refine h2.congr_fun fun n => ?_
  have h3 : UnitAddTorus.mFourier n (fun i => (((2 : ℝ)⁻¹ • ξ) i : UnitAddCircle)) =
      (trig true n ξ : ℂ) + trig false n ξ * Complex.I := by
    have := mFourier_neg_coe (-n) ξ
    rw [neg_neg] at this
    rw [this]
    have hp : phase (-n) ξ = -phase n ξ := by
      simp [phase, vecDot, intVec, Finset.sum_neg_distrib]
    simp [trig, hp]
  rw [hcoe, mFourierCoeff_torusFun hf, h3]
  simp [Complex.mul_re, Complex.mul_im]

/-! ## Integration by parts -/

/-- The `m`-th derivative in the direction `j`. -/
noncomputable def dirDeriv (j : Fin d) (m : ℕ) (f : Vec d → ℝ) (ξ : Vec d) : ℝ :=
  iteratedFDeriv ℝ m f ξ fun _ => Pi.single j 1

theorem isNear_dirDeriv {f : Vec d → ℝ} (hf : IsNear f) {m : ℕ} (hm : ContDiff ℝ m f)
    (j : Fin d) : IsNear (dirDeriv j m f) where
  continuous := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Vec d) ℝ
    fun _ => Pi.single j 1).continuous.comp (hm.continuous_iteratedFDeriv le_rfl)
  norm_le ξ h := by
    have h1 : ξ ∈ tsupport f := by
      refine support_iteratedFDeriv_subset (𝕜 := ℝ) m fun h0 => h ?_
      simp [dirDeriv, h0]
    have h2 : tsupport f ⊆ Metric.closedBall 0 (3 / 8) :=
      closure_minimal (fun x hx => by simpa using hf.norm_le x hx) Metric.isClosed_closedBall
    simpa using h2 h1

private theorem dirDeriv_succ {f : Vec d → ℝ} {m : ℕ} (hm : ContDiff ℝ (m + 1 : ℕ) f)
    (j : Fin d) (ξ : Vec d) :
    dirDeriv j (m + 1) f ξ = fderiv ℝ (dirDeriv j m f) ξ (Pi.single j 1) := by
  have h : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) ξ :=
    (hm.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)) ξ
  have h1 := fderiv_continuousMultilinear_apply_const_apply h (fun _ : Fin m => Pi.single j 1)
    (Pi.single j (1 : ℝ) : Vec d)
  unfold dirDeriv
  rw [h1, iteratedFDeriv_succ_apply_left]
  rfl

private theorem hasFDerivAt_phase (n : Fin d → ℤ) (ξ : Vec d) :
    HasFDerivAt (phase n)
      (Real.pi • ∑ i, (n i : ℝ) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) ξ := by
  have h : phase n = fun x => (Real.pi • ∑ i, (n i : ℝ) •
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := by
    funext x
    simp [phase, vecDot, intVec]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

private theorem fderiv_trig (i : Bool) (n : Fin d → ℤ) (j : Fin d) (ξ : Vec d) :
    fderiv ℝ (trig i n) ξ (Pi.single j 1) =
      Real.pi * n j * if i then -trig false n ξ else trig true n ξ := by
  have hp : (Real.pi • ∑ i, (n i : ℝ) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ))
      (Pi.single j 1) = Real.pi * n j := by
    simp [Pi.single_apply]
  cases i
  · have h : HasFDerivAt (trig false n) (Real.cos (phase n ξ) •
        (Real.pi • ∑ i, (n i : ℝ) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ))) ξ :=
      (hasFDerivAt_phase n ξ).sin
    rw [h.fderiv, _root_.smul_apply, hp]
    simp [trig, mul_comm]
  · have h : HasFDerivAt (trig true n) ((-Real.sin (phase n ξ)) •
        (Real.pi • ∑ i, (n i : ℝ) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ))) ξ :=
      (hasFDerivAt_phase n ξ).cos
    rw [h.fderiv, _root_.smul_apply, hp]
    simp [trig, mul_comm]

private theorem integral_fderiv_mul_trig {f : Vec d → ℝ} (hf : IsNear f) (h1 : ContDiff ℝ 1 f)
    (i : Bool) (n : Fin d → ℤ) (j : Fin d) :
    ∫ ξ, fderiv ℝ f ξ (Pi.single j 1) * trig i n ξ =
      -(Real.pi * n j * ∫ ξ, f ξ * if i then -trig false n ξ else trig true n ξ) := by
  have hd1 : IsNear (dirDeriv j 1 f) := isNear_dirDeriv hf (m := 1) (by exact_mod_cast h1) j
  have hd : (fun ξ => fderiv ℝ f ξ (Pi.single j 1)) = dirDeriv j 1 f := by
    funext ξ
    simp [dirDeriv]
  have hint : Integrable fun ξ => fderiv ℝ f ξ (Pi.single j 1) * trig i n ξ := by
    have := hd1.integrable_mul (continuous_trig i n)
    rwa [← hd] at this
  have hc : Continuous fun ξ => fderiv ℝ (trig i n) ξ (Pi.single j 1) :=
    ((contDiff_trig i n).continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
    (g := trig i n) (v := Pi.single j 1) hint (hf.integrable_mul hc)
    (hf.integrable_mul (continuous_trig i n))
    (fun ξ _ => (h1.differentiable one_ne_zero) ξ)
    (fun ξ _ => ((contDiff_trig i n).differentiable (by simp)) ξ)
  have h3 : ∫ ξ, f ξ * fderiv ℝ (trig i n) ξ (Pi.single j 1) =
      Real.pi * n j * ∫ ξ, f ξ * if i then -trig false n ξ else trig true n ξ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fderiv_trig]
    ring
  rw [h3] at h2
  linarith

/-- Integration by parts `m` times. -/
theorem sq_fourierCoef_dirDeriv {f : Vec d → ℝ} (hf : IsNear f) {m : ℕ} (hm : ContDiff ℝ m f)
    (j : Fin d) (n : Fin d → ℤ) :
    fourierCoef (dirDeriv j m f) true n ^ 2 + fourierCoef (dirDeriv j m f) false n ^ 2 =
      (Real.pi * n j) ^ (2 * m) * (fourierCoef f true n ^ 2 + fourierCoef f false n ^ 2) := by
  induction m with
  | zero =>
    have : dirDeriv j 0 f = f := by
      funext ξ
      simp [dirDeriv]
    simp [this]
  | succ m ih =>
    have hm' : ContDiff ℝ m f := hm.of_le (by exact_mod_cast Nat.le_succ m)
    set g := dirDeriv j m f with hg
    have hgn : IsNear g := isNear_dirDeriv hf hm' j
    have hg1 : ContDiff ℝ 1 g := by
      have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ m f) :=
        hm.iteratedFDeriv_right (by exact_mod_cast le_of_eq (Nat.add_comm 1 m))
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Vec d) ℝ
        fun _ => Pi.single j 1).contDiff.comp h1
    have hs : dirDeriv j (m + 1) f = fun ξ => fderiv ℝ g ξ (Pi.single j 1) :=
      funext fun ξ => dirDeriv_succ hm j ξ
    have ht : fourierCoef (dirDeriv j (m + 1) f) true n =
        Real.pi * n j * fourierCoef g false n := by
      unfold fourierCoef
      rw [hs, integral_fderiv_mul_trig hgn hg1]
      simp only [ite_true, mul_neg, integral_neg]
      ring
    have hff : fourierCoef (dirDeriv j (m + 1) f) false n =
        -(Real.pi * n j) * fourierCoef g true n := by
      unfold fourierCoef
      rw [hs, integral_fderiv_mul_trig hgn hg1]
      simp only [Bool.false_eq_true, ite_false]
      ring
    have ih' := ih hm'
    rw [ht, hff, show 2 * (m + 1) = 2 * m + 2 from by ring, pow_add]
    linear_combination (Real.pi * (n j : ℝ)) ^ 2 * ih'

end HDHC.LoadK6
