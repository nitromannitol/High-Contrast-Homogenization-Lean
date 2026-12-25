module

public import HDHC.Proofs.Cell.TraceOperations.Limits
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# The product of a function of `H¹(O)` with a Lipschitz function

First part of `HDHC.TraceOperations.Stmt`. The Lipschitz function is mollified; the trace identity
of `u` holds for the field `ψ_n Φ`, and one passes to the limit.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace HDHC.CellC2

variable {d : ℕ}

/-- Smooth approximation of a Lipschitz function: uniformly on the closed box, with derivatives
bounded by the Lipschitz constant and convergent in `L²(O)`. -/
theorem exists_smooth_approx_lipschitz (O : Box d) {ψ : Vec d → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) :
    ∃ φ : ℕ → Vec d → ℝ, ∃ δ : ℕ → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto δ atTop (𝓝 0) ∧ (∀ n, ∀ x ∈ O.closedSet, |φ n x - ψ x| ≤ δ n) ∧
      (∀ n i, ∀ x ∈ O.closedSet, |(fderiv ℝ (φ n) x) (Pi.single i 1)| ≤ K) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) -
        (fderiv ℝ ψ x) (Pi.single i 1)) 2 (volume.restrict O.toSet)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := O.isCompact_closedSet.isBounded.exists_norm_le
  set B : Set (Vec d) := Metric.closedBall 0 (R + 2) with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  set V : Vec d → ℝ := B.indicator ψ with hVdef
  set W : Fin d → Vec d → ℝ := fun i => B.indicator fun y => (fderiv ℝ ψ y) (Pi.single i 1)
    with hWdef
  have hfin : IsFiniteMeasure ((volume : Measure (Vec d)).restrict B) :=
    ⟨by simpa using hBc.measure_lt_top⟩
  have hbound : ∀ i y, ‖(fderiv ℝ ψ y) (Pi.single i 1)‖ ≤ K := by
    intro i y
    refine ((fderiv ℝ ψ y).le_opNorm _).trans ?_
    have h1 : ‖(Pi.single i 1 : Vec d)‖ = 1 := by rw [Pi.norm_single, norm_one]
    rw [h1, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hψ
  have hV : MemLp V 2 volume := by
    rw [hVdef, memLp_indicator_iff_restrict measurableSet_closedBall]
    obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hψ.continuous.continuousOn
    refine MemLp.of_bound hψ.continuous.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact hC x hx
  have hW : ∀ i, MemLp (W i) 2 volume := by
    intro i
    simp only [hWdef]
    rw [memLp_indicator_iff_restrict measurableSet_closedBall]
    exact MemLp.of_bound (measurable_fderiv_apply_const ℝ ψ _).aestronglyMeasurable K
      (Eventually.of_forall (hbound i))
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => by
    simpa [hδdef] using one_div_le_one_div_of_le (α := ℝ) one_pos
      (le_add_of_nonneg_left (n.cast_nonneg))
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hVl : LocallyIntegrable V volume := hV.locallyIntegrable one_le_two
  -- the samples of points of the closed box lie in the ball
  have hmem : ∀ n, ∀ x ∈ O.closedSet, ∀ y, ‖x - y‖ ≤ δ n → y ∈ B := by
    intro n x hx y hy
    rw [hB, mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub x y
    linarith [hR x hx, hδ1 n]
  have hnn : ∀ n (t : Vec d), 0 ≤ kern (δ n) t := fun n t =>
    Homogenization.scaledConvexApproxKernel_nonneg
      Homogenization.isConvexApproxKernel_unitConvexApproxKernel (hδ0 n) t
  have hki : ∀ n (x : Vec d), Integrable fun y => kern (δ n) (x - y) := fun n x =>
    (Homogenization.integrable_scaledConvexApproxKernel
      Homogenization.isConvexApproxKernel_unitConvexApproxKernel (hδ0 n)).comp_sub_left x
  have hk1 : ∀ n (x : Vec d), ∫ y, kern (δ n) (x - y) = 1 := fun n x => by
    rw [integral_sub_left_eq_self (fun y => kern (δ n) y) volume x]
    exact Homogenization.integral_scaledConvexApproxKernel
      Homogenization.isConvexApproxKernel_unitConvexApproxKernel (hδ0 n)
  have hsupp : ∀ n (x y : Vec d), kern (δ n) (x - y) ≠ 0 → ‖x - y‖ ≤ δ n := fun n x y h =>
    not_lt.1 fun h' => h (kern_eq_zero (hδ0 n) h')
  -- an average of a function with `|f y - a| ≤ M` differs from `a` by at most `M`
  have havg : ∀ n (x : Vec d) (f : Vec d → ℝ) (a M : ℝ), AEStronglyMeasurable f volume →
      (∀ y, kern (δ n) (x - y) ≠ 0 → |f y - a| ≤ M) →
      |(∫ y, kern (δ n) (x - y) * f y) - a| ≤ M := by
    intro n x f a M hf hfa
    have hle : ∀ y, ‖kern (δ n) (x - y) * (f y - a)‖ ≤ kern (δ n) (x - y) * M := by
      intro y
      rw [norm_mul, Real.norm_of_nonneg (hnn _ _), Real.norm_eq_abs]
      by_cases h : kern (δ n) (x - y) = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (hfa y h) (hnn _ _)
    have hkm : AEStronglyMeasurable (fun y => kern (δ n) (x - y)) volume :=
      (hki n x).aestronglyMeasurable
    have i1 : Integrable fun y => kern (δ n) (x - y) * (f y - a) :=
      ((hki n x).mul_const M).mono' (hkm.mul (hf.sub aestronglyMeasurable_const))
        (Eventually.of_forall hle)
    have e : (∫ y, kern (δ n) (x - y) * f y) - a = ∫ y, kern (δ n) (x - y) * (f y - a) := by
      have i2 : Integrable fun y => kern (δ n) (x - y) * f y := by
        refine (i1.add ((hki n x).mul_const a)).congr (Eventually.of_forall fun y => ?_)
        simp only [Pi.add_apply]
        ring
      have : ∫ y, kern (δ n) (x - y) * a = a := by rw [integral_mul_const, hk1, one_mul]
      conv_lhs => rw [← this]
      rw [← integral_sub i2 ((hki n x).mul_const a)]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hki n x).mul_const M)
      (Eventually.of_forall hle)).trans_eq ?_
    rw [integral_mul_const, hk1, one_mul]
  -- the derivative of the mollification
  have hder : ∀ n i, ∀ x ∈ O.closedSet, (fderiv ℝ (moll (δ n) V) x) (Pi.single i 1) =
      moll (δ n) (W i) x := by
    intro n i x hx
    set χ : Vec d → ℝ := fun y => kern (δ n) (x - y) with hχ
    have hχs : ContDiff ℝ (⊤ : ℕ∞) χ :=
      (contDiff_kern (δ n)).comp (contDiff_const.sub contDiff_id)
    have hχc : HasCompactSupport χ :=
      (hasCompactSupport_kern (hδ0 n)).comp_homeomorph (Homeomorph.subLeft x)
    obtain ⟨D, hD⟩ := hχs.lipschitzWith_of_hasCompactSupport hχc (by simp)
    have hχd : ∀ y, lineDeriv ℝ χ y (-Pi.single i 1) =
        (fderiv ℝ (kern (δ n)) (x - y)) (Pi.single i 1) := by
      intro y
      have hK : Differentiable ℝ (kern (d := d) (δ n)) :=
        (contDiff_kern _).differentiable (by simp)
      have h := (hK (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
      rw [((hχs.differentiable (by simp)) y).lineDeriv_eq_fderiv,
        show fderiv ℝ χ y = _ from h.fderiv]
      simp
    have hzero : ∀ y, (fderiv ℝ (kern (δ n)) (x - y)) (Pi.single i 1) * V y =
        (fderiv ℝ (kern (δ n)) (x - y)) (Pi.single i 1) * ψ y := by
      intro y
      by_cases h : ‖x - y‖ ≤ δ n
      · rw [hVdef, Set.indicator_of_mem (hmem n x hx y h)]
      have h0 : fderiv ℝ (kern (δ n)) (x - y) = 0 := by
        have : kern (d := d) (δ n) =ᶠ[𝓝 (x - y)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 h)]
            with t ht
          exact kern_eq_zero (hδ0 n) ht
        rw [this.fderiv_eq]
        simp
      simp [h0]
    rw [fderiv_moll (hδ0 n) hVl, moll_apply]
    simp only [hzero]
    simp only [← hχd]
    rw [← hψ.integral_lineDeriv_mul_eq hD hχc (Pi.single i 1)]
    refine integral_congr_ae ?_
    filter_upwards [hψ.ae_differentiableAt (μ := volume)] with y hy
    rw [hy.lineDeriv_eq_fderiv, mul_comm]
    by_cases h : χ y = 0
    · simp only [hχ] at h
      simp [hχ, h]
    rw [hWdef]
    simp only [Set.indicator_of_mem (hmem n x hx y (hsupp n x y h))]
    rfl
  refine ⟨fun n => moll (δ n) V, fun n => K * δ n, fun n => contDiff_moll (hδ0 n) hVl,
    by simpa using hδt.const_mul (K : ℝ), fun n x hx => ?_, fun n i x hx => ?_, fun i => ?_⟩
  · simp only [moll_apply]
    refine havg n x V _ _ hV.aestronglyMeasurable fun y hy => ?_
    have h := hsupp n x y hy
    rw [hVdef, Set.indicator_of_mem (hmem n x hx y h), ← Real.dist_eq]
    refine (hψ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rwa [dist_comm, dist_eq_norm]
  · rw [hder n i x hx, moll_apply]
    have := havg n x (W i) 0 K (hW i).aestronglyMeasurable fun y _ => by
      rw [sub_zero, hWdef, ← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self _ _).trans (hbound i y)
    simpa using this
  · have h1 : Tendsto (fun n => eLpNorm (fun x => moll (δ n) (W i) x - W i x) 2
        (volume.restrict O.toSet)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_moll (hW i) hδ0 hδt) (fun _ => zero_le)
        fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
    refine h1.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
    have hxc := O.toSet_subset_closedSet hx
    have hxB : x ∈ B := hmem n x hxc x (by simpa using (hδ0 n).le)
    rw [hder n i x hxc, hWdef]
    simp only [Set.indicator_of_mem hxB]

/-- **The product with a Lipschitz function** is in `H¹(O)`, with the product rule and the trace
`ψ g`. -/
theorem exists_mul_lipschitz {O : Box d} (hO : O.IsNondegenerate) {u : H1Function O.toSet}
    {g : Vec d → ℝ} (hu : IsTrace O u g) {ψ : Vec d → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    ∃ w : H1Function O.toSet, (∀ x, w.toFun x = ψ x * u.toFun x) ∧
      (∀ x i, w.grad x i = u.toFun x * (fderiv ℝ ψ x) (Pi.single i 1) + ψ x * u.grad x i) ∧
      IsTrace O w fun x => ψ x * g x := by
  have := isFiniteMeasure_restrict_box O
  obtain ⟨φ, δ, hφ, hδ, hsup, hdb, hdt⟩ := exists_smooth_approx_lipschitz O hψ
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hψb : ∀ᵐ x ∂volume.restrict O.toSet, x ∈ O.closedSet := by
    filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
    exact O.toSet_subset_closedSet hx
  have hσ : ∀ᵐ x ∂O.surface, x ∈ O.closedSet :=
    (O.ae_surface_mem_boundary hO).mono fun _ h => h.1
  have hψm : AEStronglyMeasurable ψ (volume.restrict O.toSet) :=
    hψ.continuous.aestronglyMeasurable
  have hDψm : ∀ i, AEStronglyMeasurable (fun x => (fderiv ℝ ψ x) (Pi.single i 1))
      (volume.restrict O.toSet) := fun i =>
    (measurable_fderiv_apply_const ℝ ψ _).aestronglyMeasurable
  have hDψ : ∀ i, MemLp (fun x => (fderiv ℝ ψ x) (Pi.single i 1) * u.toFun x) 2
      (volume.restrict O.toSet) := by
    intro i
    refine (u.memL2.const_mul (K : ℝ)).mono ((hDψm i).mul u.memL2.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg K.coe_nonneg]
    refine mul_le_mul_of_nonneg_right (((fderiv ℝ ψ x).le_opNorm _).trans ?_) (norm_nonneg _)
    rw [Pi.norm_single, norm_one, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hψ
  have hmul : ∀ (μ : Measure (Vec d)) (f : Vec d → ℝ), MemLp f 2 μ → (∀ᵐ x ∂μ, x ∈ O.closedSet) →
      MemLp (fun x => ψ x * f x) 2 μ := by
    intro μ f hf hμ
    refine (hf.const_mul C).mono
      (hψ.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hμ] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_abs_self C)) (norm_nonneg _)
  set w : Vec d → ℝ := fun x => ψ x * u.toFun x with hwdef
  set Dw : Vec d → Vec d := fun x i =>
    u.toFun x * (fderiv ℝ ψ x) (Pi.single i 1) + ψ x * u.grad x i with hDwdef
  set g' : Vec d → ℝ := fun x => ψ x * g x with hg'def
  have hw : MemLp w 2 (volume.restrict O.toSet) := hmul _ _ u.memL2 hψb
  have hDw : ∀ i, MemLp (fun x => Dw x i) 2 (volume.restrict O.toSet) := by
    intro i
    refine MemLp.add ?_ (hmul _ _ (u.gradMemL2 i) hψb)
    simpa only [mul_comm] using hDψ i
  have hg' : MemLp g' 2 O.surface := hmul _ _ hu.memL2 hσ
  have hid : ∀ Φ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) Φ →
      ∫ x in O.toSet, (w x * divergence Φ x + vecDot (Dw x) (Φ x)) =
        ∫ x, g' x * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
    intro Φ hΦ
    have hφL : ∀ n, MemLp (φ n) 2 (volume.restrict O.toSet) := fun n =>
      memLp_box_of_continuous O (hφ n).continuous
    have hφ1 : ∀ n (μ : Measure (Vec d)) (f : Vec d → ℝ), MemLp f 2 μ →
        (∀ᵐ x ∂μ, x ∈ O.closedSet) → MemLp (fun x => φ n x * f x) 2 μ := by
      intro n μ f hf hμ
      obtain ⟨Cn, hCn⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn
        (hφ n).continuous.continuousOn
      refine (hf.const_mul Cn).mono
        ((hφ n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards [hμ] with x hx
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hCn x hx).trans (le_abs_self Cn)) (norm_nonneg _)
    have hDφc : ∀ n i, Continuous fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) := fun n i =>
      ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hDφu : ∀ n i, MemLp (fun x => u.toFun x * (fderiv ℝ (φ n) x) (Pi.single i 1)) 2
        (volume.restrict O.toSet) := by
      intro n i
      refine (u.memL2.const_mul (K : ℝ)).mono
        (u.memL2.aestronglyMeasurable.mul (hDφc n i).aestronglyMeasurable) ?_
      filter_upwards [hψb] with x hx
      rw [norm_mul, norm_mul, Real.norm_of_nonneg K.coe_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdb n i x hx) (norm_nonneg _)
    have hdiff : ∀ n (μ : Measure (Vec d)) (f : Vec d → ℝ), MemLp f 2 μ →
        (∀ᵐ x ∂μ, x ∈ O.closedSet) → ∀ᵐ x ∂μ, |φ n x * f x - ψ x * f x| ≤ δ n * |f x| := by
      intro n μ f _ hμ
      filter_upwards [hμ] with x hx
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hsup n x hx) (abs_nonneg _)
    have hconv : ∀ (μ : Measure (Vec d)) (f : Vec d → ℝ), MemLp f 2 μ →
        (∀ᵐ x ∂μ, x ∈ O.closedSet) →
        Tendsto (fun n => eLpNorm (fun x => φ n x * f x - ψ x * f x) 2 μ) atTop (𝓝 0) :=
      fun μ f hf hμ => tendsto_eLpNorm_of_le_const_mul
        (fun n => (hφ1 n μ f hf hμ).aestronglyMeasurable.sub
          (hmul μ f hf hμ).aestronglyMeasurable) hf hδ fun n => hdiff n μ f hf hμ
    refine green_of_tendsto hO (wn := fun n x => φ n x * u.toFun x)
      (Dwn := fun n x i => u.toFun x * (fderiv ℝ (φ n) x) (Pi.single i 1) + φ n x * u.grad x i)
      (gn := fun n x => φ n x * g x)
      (fun n => hφ1 n _ _ u.memL2 hψb) hw
      (fun n i => (hDφu n i).add (hφ1 n _ _ (u.gradMemL2 i) hψb)) hDw
      (fun n => hφ1 n _ _ hu.memL2 hσ) hg' (hconv _ _ u.memL2 hψb) (fun i => ?_)
      (hconv _ _ hu.memL2 hσ) hΦ fun n => ?_
    · have h1 := tendsto_eLpNorm_comp_bdd_mul (μ := volume.restrict O.toSet) (f := u.toFun)
        (a := fun x => (fderiv ℝ ψ x) (Pi.single i 1))
        (an := fun n x => (fderiv ℝ (φ n) x) (Pi.single i 1)) u.memL2
        (fun n => (hDφc n i).aestronglyMeasurable) (hDψm i) (hdt i) (b := fun t => max (-K : ℝ)
          (min t K)) (by fun_prop) (2 * K) (fun n x => by
          have hc : ∀ t : ℝ, |max (-K : ℝ) (min t K)| ≤ K := fun t =>
            abs_le.2 ⟨le_max_left _ _, max_le (by simp) (min_le_right _ _)⟩
          refine (abs_sub _ _).trans ?_
          linarith [hc ((fderiv ℝ (φ n) x) (Pi.single i 1)),
            hc ((fderiv ℝ ψ x) (Pi.single i 1))])
      have h2 := tendsto_eLpNorm_add h1 (hconv _ _ (u.gradMemL2 i) hψb)
      refine h2.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [hψb] with x hx
      have hcl : ∀ t : ℝ, |t| ≤ K → max (-K : ℝ) (min t K) = t := fun t ht => by
        rw [min_eq_left (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
      have hψd : |(fderiv ℝ ψ x) (Pi.single i 1)| ≤ K := by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ ψ x).le_opNorm _).trans ?_
        rw [Pi.norm_single, norm_one, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hψ
      simp only [hDwdef, hcl _ (hdb n i x hx), hcl _ hψd]
      ring
    · have key := hu.green (fun y => φ n y • Φ y) ((hφ n).smul hΦ)
      have hdiv : ∀ x, divergence (fun y => φ n y • Φ y) x =
          φ n x * divergence Φ x + ∑ i, (fderiv ℝ (φ n) x) (Pi.single i 1) * Φ x i := by
        intro x
        unfold divergence
        rw [fderiv_fun_smul ((hφ n).differentiable (by simp) x) (hΦ.differentiable (by simp) x),
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      have hn : ∀ x, g x * vecDot (φ n x • Φ x) (O.outerNormal x) =
          φ n x * g x * vecDot (Φ x) (O.outerNormal x) := by
        intro x
        have : vecDot (φ n x • Φ x) (O.outerNormal x) =
            φ n x * vecDot (Φ x) (O.outerNormal x) := by
          unfold vecDot
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [this]; ring
      simp only [hn] at key
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) key
      have e : vecDot (fun i => u.toFun x * (fderiv ℝ (φ n) x) (Pi.single i 1) +
            φ n x * u.grad x i) (Φ x) =
          u.toFun x * ∑ i, (fderiv ℝ (φ n) x) (Pi.single i 1) * Φ x i +
            vecDot (u.grad x) (φ n x • Φ x) := by
        unfold vecDot
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]; ring
      simp only [e, hdiv]
      ring
  obtain ⟨W, h1, h2, h3⟩ := exists_h1_of_green hO hw hDw hg' hid
  exact ⟨W, fun x => by rw [h1], fun x i => by rw [h2], h3⟩

end HDHC.CellC2
