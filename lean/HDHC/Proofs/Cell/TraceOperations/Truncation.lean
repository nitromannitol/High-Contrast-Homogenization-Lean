module

public import HDHC.Proofs.Cell.TraceOperations.Limits

/-!
# The truncation `max(u - c, 0)` of a function of `H¹(O)`

Second part of `HDHC.TraceOperations.Stmt`. First the chain rule, with the trace, for smooth
functions of one variable with derivative bounded by one; then these functions tend to the
positive part.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC.CellC2

variable {d : ℕ}

/-- The chain rule with the trace, for a smooth function with `|G'| ≤ 1`. -/
theorem green_comp_smooth (hT : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {u : H1Function O.toSet} {g : Vec d → ℝ} (hu : IsTrace O u g) {G : ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG1 : ∀ t, |deriv G t| ≤ 1)
    {Φ : Vec d → Vec d} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ∫ x in O.toSet, (G (u.toFun x) * divergence Φ x +
        vecDot (fun i => deriv G (u.toFun x) * u.grad x i) (Φ x)) =
      ∫ x, G (g x) * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
  have := isFiniteMeasure_restrict_box O
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hGc : Continuous (deriv G) := hG.continuous_deriv (by exact_mod_cast le_top)
  have hlip : ∀ s t, |G s - G t| ≤ |s - t| := by
    intro s t
    have h : LipschitzWith 1 G := lipschitzWith_of_nnnorm_deriv_le hGd fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
      exact hG1 x
    simpa [Real.dist_eq] using h.dist_le_mul s t
  have hGmem : ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ] (f : Vec d → ℝ), MemLp f 2 μ →
      MemLp (fun x => G (f x)) 2 μ := by
    intro μ _ f hf
    refine (hf.norm.add (memLp_const (|G 0|))).mono
      (hG.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    refine le_trans ?_ (le_abs_self _)
    have h1 := hlip (f x) 0
    rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (G (f x)) (G 0)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  obtain ⟨φ, hφ, hL, hD, htr⟩ := exists_smooth_approx_trace hT hO hu
  have hGD : ∀ (f : Vec d → ℝ) (i : Fin d), AEStronglyMeasurable f (volume.restrict O.toSet) →
      MemLp (fun x => deriv G (f x) * u.grad x i) 2 (volume.restrict O.toSet) := by
    intro f i hf
    refine (u.gradMemL2 i).mono ((hGc.comp_aestronglyMeasurable hf).mul
      (u.gradMemL2 i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hG1 _)
  have hφL : ∀ n, MemLp (φ n) 2 (volume.restrict O.toSet) := fun n =>
    memLp_box_of_continuous O (hφ n).continuous
  have hφσ : ∀ n, MemLp (φ n) 2 O.surface := fun n =>
    O.memLp_surface_of_continuousOn hO (hφ n).continuous.continuousOn 2
  have hcomp : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun x => G (φ n x) := fun n => hG.comp (hφ n)
  have hchain : ∀ n x i, (fderiv ℝ (fun y => G (φ n y)) x) (Pi.single i 1) =
      deriv G (φ n x) * (fderiv ℝ (φ n) x) (Pi.single i 1) := by
    intro n x i
    have h := (hGd (φ n x)).hasDerivAt.comp_hasFDerivAt x
      ((hφ n).differentiable (by simp) x).hasFDerivAt
    rw [Function.comp_def] at h
    rw [h.fderiv]
    rfl
  have hGDn : ∀ n i, MemLp (fun x => deriv G (φ n x) * (fderiv ℝ (φ n) x) (Pi.single i 1)) 2
      (volume.restrict O.toSet) := by
    intro n i
    simp only [← hchain]
    exact memLp_box_of_continuous O
      (((hcomp n).continuous_fderiv (by simp)).clm_apply continuous_const)
  refine green_of_tendsto hO (wn := fun n x => G (φ n x))
    (Dwn := fun n x i => deriv G (φ n x) * (fderiv ℝ (φ n) x) (Pi.single i 1))
    (gn := fun n x => G (φ n x))
    (fun n => hGmem _ _ (hφL n)) (hGmem _ _ u.memL2) hGDn
    (fun i => hGD _ i u.memL2.aestronglyMeasurable)
    (fun n => hGmem _ _ (hφσ n)) (hGmem _ _ hu.memL2) ?_ (fun i => ?_) ?_ hΦ fun n => ?_
  · exact tendsto_eLpNorm_of_le
      (fun n => (hGmem _ _ (hφL n)).aestronglyMeasurable.sub
        (hGmem _ _ u.memL2).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun x => hlip _ _) hL
  · have h1 : Tendsto (fun n => eLpNorm (fun x => deriv G (φ n x) *
        ((fderiv ℝ (φ n) x) (Pi.single i 1) - u.grad x i)) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_le (fun n => ?_) (fun n => Eventually.of_forall fun x => ?_) (hD i)
      · exact (hGc.comp_aestronglyMeasurable (hφL n).aestronglyMeasurable).mul
          ((memLp_box_of_continuous O (((hφ n).continuous_fderiv (by simp)).clm_apply
            continuous_const)).aestronglyMeasurable.sub (u.gradMemL2 i).aestronglyMeasurable)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hG1 _)
    have h2 := tendsto_eLpNorm_comp_bdd_mul (μ := volume.restrict O.toSet)
      (f := fun x => u.grad x i) (a := u.toFun) (an := φ) (u.gradMemL2 i)
      (fun n => (hφL n).aestronglyMeasurable) u.memL2.aestronglyMeasurable hL hGc 2
      fun n x => (abs_sub _ _).trans (by linarith [hG1 (φ n x), hG1 (u.toFun x)])
    refine (tendsto_eLpNorm_add h1 h2).congr fun n => congrArg (fun f => eLpNorm f 2 _) ?_
    funext x
    ring
  · exact tendsto_eLpNorm_of_le
      (fun n => (hGmem _ _ (hφσ n)).aestronglyMeasurable.sub
        (hGmem _ _ hu.memL2).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun x => hlip _ _) htr
  · have h := (isTrace_smooth hO _ (hcomp n)).green Φ hΦ
    rw [smoothH1_toFun, smoothH1_grad] at h
    simpa only [hchain] using h

/-- A smooth approximation of `t ↦ max(t - c, 0)`, with `e > 0` small. -/
noncomputable def posApprox (c e t : ℝ) : ℝ :=
  ((t - c - e) + √((t - c - e) ^ 2 + e ^ 4)) / 2

theorem contDiff_posApprox (c : ℝ) {e : ℝ} (he : 0 < e) :
    ContDiff ℝ (⊤ : ℕ∞) (posApprox c e) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => t - c - e :=
    (contDiff_id.sub contDiff_const).sub contDiff_const
  have h : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => √((t - c - e) ^ 2 + e ^ 4) :=
    ((hs.pow 2).add contDiff_const).sqrt fun t => by positivity
  exact (hs.add h).div_const 2

theorem deriv_posApprox (c : ℝ) {e : ℝ} (he : 0 < e) (t : ℝ) :
    deriv (posApprox c e) t = (1 + (t - c - e) / √((t - c - e) ^ 2 + e ^ 4)) / 2 := by
  have hs : HasDerivAt (fun t : ℝ => t - c - e) 1 t :=
    ((hasDerivAt_id' t).sub_const c).sub_const e
  have hpos : 0 < (t - c - e) ^ 2 + e ^ 4 := by positivity
  have h := (hs.add (((hs.pow 2).add_const (e ^ 4)).sqrt hpos.ne')).div_const 2
  refine h.deriv.trans ?_
  have := (Real.sqrt_pos.2 hpos).ne'
  simp only [Pi.pow_apply]
  push_cast
  field_simp

theorem abs_deriv_posApprox_le (c : ℝ) {e : ℝ} (he : 0 < e) (t : ℝ) :
    |deriv (posApprox c e) t| ≤ 1 := by
  rw [deriv_posApprox c he]
  have hpos : 0 < √((t - c - e) ^ 2 + e ^ 4) := Real.sqrt_pos.2 (by positivity)
  have h : |(t - c - e) / √((t - c - e) ^ 2 + e ^ 4)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have := abs_le.1 h
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

theorem abs_posApprox_sub_le (c : ℝ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (t : ℝ) :
    |posApprox c e t - max (t - c) 0| ≤ 2 * e := by
  set s := t - c - e with hs
  have h1 : |s| ≤ √(s ^ 2 + e ^ 4) := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have h2 : √(s ^ 2 + e ^ 4) ≤ |s| + e ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs s, abs_nonneg s, mul_nonneg (abs_nonneg s) (sq_nonneg e)]
  have h3 : e ^ 2 ≤ e := by nlinarith
  have h4 : t - c = s + e := by rw [hs]; ring
  unfold posApprox
  rw [← hs, h4, abs_le]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at h1 h2
    rw [max_eq_left (by linarith)]
    constructor <;> linarith
  · rw [abs_of_nonpos h] at h1 h2
    rcases le_total (s + e) 0 with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith

theorem tendsto_deriv_posApprox (c t : ℝ) {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (h0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => deriv (posApprox c (e n)) t) atTop (𝓝 (if c < t then 1 else 0)) := by
  simp only [fun n => deriv_posApprox c (he n) t]
  have hs : Tendsto (fun n => t - c - e n) atTop (𝓝 (t - c)) := by
    simpa using h0.const_sub (t - c)
  rcases eq_or_ne t c with rfl | hne
  · have e1 : ∀ n, (1 + (t - t - e n) / √((t - t - e n) ^ 2 + e n ^ 4)) / 2 =
        (1 - 1 / √(1 + e n ^ 2)) / 2 := by
      intro n
      have h1 : √((t - t - e n) ^ 2 + e n ^ 4) = e n * √(1 + e n ^ 2) := by
        rw [show (t - t - e n) ^ 2 + e n ^ 4 = e n ^ 2 * (1 + e n ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (he n).le]
      have h2 : √(1 + e n ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have h3 := (he n).ne'
      rw [h1]
      field_simp
      ring
    simp only [e1, lt_self_iff_false, ite_false]
    have h4 := (((h0.pow 2).const_add 1).sqrt)
    have h5 : Tendsto (fun n => (1 - 1 / √(1 + e n ^ 2)) / 2) atTop
        (𝓝 ((1 - 1 / √(1 + 0 ^ 2)) / 2)) :=
      ((tendsto_const_nhds.div h4 (by simp)).const_sub 1).div_const 2
    simpa using h5
  · have h1 : Tendsto (fun n => √((t - c - e n) ^ 2 + e n ^ 4)) atTop (𝓝 |t - c|) := by
      have := ((hs.pow 2).add (h0.pow 4)).sqrt
      simpa [Real.sqrt_sq_eq_abs] using this
    have h2 := ((hs.div h1 (abs_ne_zero.2 (sub_ne_zero.2 hne))).const_add 1).div_const 2
    have e2 : (1 + (t - c) / |t - c|) / 2 = if c < t then 1 else 0 := by
      split_ifs with h
      · rw [abs_of_pos (sub_pos.2 h), div_self (sub_ne_zero.2 hne)]; norm_num
      · have h' : t - c < 0 := sub_neg.2 (lt_of_le_of_ne (not_lt.1 h) hne)
        rw [abs_of_neg h', div_neg, div_self h'.ne]; norm_num
    rwa [e2] at h2

/-- **The truncation** `max(u - c, 0)` is in `H¹(O)`, with gradient `1_{u > c} ∇u` and trace
`max(g - c, 0)`. -/
theorem exists_max_sub (hT : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {u : H1Function O.toSet} {g : Vec d → ℝ} (hu : IsTrace O u g) (c : ℝ) :
    ∃ w : H1Function O.toSet, (∀ x, w.toFun x = max (u.toFun x - c) 0) ∧
      (∀ x, w.grad x = {y | c < u.toFun y}.indicator u.grad x) ∧
      IsTrace O w fun x => max (g x - c) 0 := by
  have := isFiniteMeasure_restrict_box O
  set χ : ℝ → ℝ := fun t => if c < t then 1 else 0 with hχ
  have hχm : Measurable χ :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hum := u.memL2.aestronglyMeasurable
  have hχu : AEStronglyMeasurable (fun x => χ (u.toFun x)) (volume.restrict O.toSet) :=
    (hχm.comp_aemeasurable hum.aemeasurable).aestronglyMeasurable
  have hDw : ∀ i, MemLp (fun x => χ (u.toFun x) * u.grad x i) 2 (volume.restrict O.toSet) := by
    intro i
    refine (u.gradMemL2 i).mono (hχu.mul (u.gradMemL2 i).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    simp only [hχ]; split_ifs <;> simp
  have hmax : ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ] (f : Vec d → ℝ), MemLp f 2 μ →
      MemLp (fun x => max (f x - c) 0) 2 μ := by
    intro μ _ f hf
    have h := hf.sub (memLp_const c)
    refine h.mono ((h.aestronglyMeasurable.aemeasurable.max
      aemeasurable_const).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (norm_nonneg _)
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    simpa [he] using one_div_le_one_div_of_le (α := ℝ) one_pos
      (le_add_of_nonneg_left (n.cast_nonneg))
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hGmem : ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ] (f : Vec d → ℝ), MemLp f 2 μ →
      ∀ n, MemLp (fun x => posApprox c (e n) (f x)) 2 μ := by
    intro μ _ f hf n
    have hm : AEStronglyMeasurable (fun x => posApprox c (e n) (f x)) μ :=
      (contDiff_posApprox c (he0 n)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
    refine ((hmax μ f hf).norm.add (memLp_const (2 : ℝ))).mono hm (Eventually.of_forall fun x => ?_)
    refine le_trans ?_ (le_abs_self _)
    have h1 := abs_posApprox_sub_le c (he0 n) (he1 n) (f x)
    have h2 := abs_sub_abs_le_abs_sub (posApprox c (e n) (f x)) (max (f x - c) 0)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith [he1 n]
  have hunif : ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ] (f : Vec d → ℝ), MemLp f 2 μ →
      Tendsto (fun n => eLpNorm (fun x => posApprox c (e n) (f x) - max (f x - c) 0) 2 μ)
        atTop (𝓝 0) := by
    intro μ _ f hf
    refine tendsto_eLpNorm_of_le_const_mul (g := fun _ => (1 : ℝ)) (c := fun n => 2 * e n)
      (fun n => (hGmem μ f hf n).aestronglyMeasurable.sub (hmax μ f hf).aestronglyMeasurable)
      (memLp_const 1) (by simpa using het.const_mul 2) fun n => Eventually.of_forall fun x => ?_
    rw [abs_one, mul_one]
    exact abs_posApprox_sub_le c (he0 n) (he1 n) (f x)
  have hGD : ∀ n i, MemLp (fun x => deriv (posApprox c (e n)) (u.toFun x) * u.grad x i) 2
      (volume.restrict O.toSet) := by
    intro n i
    have hc : Continuous (deriv (posApprox c (e n))) :=
      (contDiff_posApprox c (he0 n)).continuous_deriv (by exact_mod_cast le_top)
    refine (u.gradMemL2 i).mono ((hc.comp_aestronglyMeasurable hum).mul
      (u.gradMemL2 i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_deriv_posApprox_le c (he0 n) _)
  have hid : ∀ Φ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) Φ →
      ∫ x in O.toSet, (max (u.toFun x - c) 0 * divergence Φ x +
          vecDot (fun i => χ (u.toFun x) * u.grad x i) (Φ x)) =
        ∫ x, max (g x - c) 0 * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
    intro Φ hΦ
    refine green_of_tendsto hO (wn := fun n x => posApprox c (e n) (u.toFun x))
      (Dwn := fun n x i => deriv (posApprox c (e n)) (u.toFun x) * u.grad x i)
      (gn := fun n x => posApprox c (e n) (g x))
      (hGmem _ _ u.memL2) (hmax _ _ u.memL2) hGD hDw (hGmem _ _ hu.memL2) (hmax _ _ hu.memL2)
      (hunif _ _ u.memL2) (fun i => ?_) (hunif _ _ hu.memL2) hΦ fun n =>
        green_comp_smooth hT hO hu (contDiff_posApprox c (he0 n))
          (abs_deriv_posApprox_le c (he0 n)) hΦ
    have h := tendsto_eLpNorm_bdd_mul (μ := volume.restrict O.toSet) (f := fun x => u.grad x i)
      (a := fun x => χ (u.toFun x))
      (an := fun n x => deriv (posApprox c (e n)) (u.toFun x)) (u.gradMemL2 i)
      (fun n => ((contDiff_posApprox c (he0 n)).continuous_deriv
        (by exact_mod_cast le_top)).comp_aestronglyMeasurable hum) hχu 2
      (fun n x => (abs_sub _ _).trans (by
        have h1 := abs_deriv_posApprox_le c (he0 n) (u.toFun x)
        have h2 : |χ (u.toFun x)| ≤ 1 := by simp only [hχ]; split_ifs <;> simp
        linarith))
      (Eventually.of_forall fun x => tendsto_deriv_posApprox c (u.toFun x) he0 het)
    refine h.congr fun n => congrArg (fun f => eLpNorm f 2 _) ?_
    funext x
    ring
  obtain ⟨W, h1, h2, h3⟩ := exists_h1_of_green hO (hmax _ _ u.memL2) hDw (hmax _ _ hu.memL2) hid
  refine ⟨W, fun x => by rw [h1], fun x => ?_, h3⟩
  rw [h2]
  funext i
  simp only [hχ, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

end HDHC.CellC2
