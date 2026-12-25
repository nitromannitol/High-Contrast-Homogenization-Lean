module

public import HDHC.Bridge.Basic
public import HDHC.Defs.Cell.SanityTrace
public import Homogenization.Geometry.ConvexDomain
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Limits in Green's formula on a box

Helpers for `HDHC.TraceZero.Stmt`, `HDHC.NormalTraceGreen.Stmt` and
`HDHC.TraceOperations.Stmt`: the integrals in the definitions of the traces are continuous for
the convergence in `L²`, and a smooth function has its restriction as trace.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC.CellC2

variable {d : ℕ}

/-- The integral against a fixed function of `L²` is continuous in `L²`. -/
theorem tendsto_integral_mul_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g b : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hb : MemLp b 2 μ) (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * b x ∂μ) atTop (𝓝 (∫ x, g x * b x ∂μ)) := by
  have hlim : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  have e : ∀ k : α → ℝ, ∀ hk : MemLp k 2 μ,
      inner ℝ (hb.toLp b) (hk.toLp k) = ∫ x, k x * b x ∂μ := by
    intro k hk
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp
  have := (tendsto_const_nhds (x := hb.toLp b)).inner (𝕜 := ℝ) hlim
  simpa only [e _ (hf _), e _ hg] using this

theorem isOpenBoundedConvexDomain_box (O : Box d) :
    Homogenization.IsOpenBoundedConvexDomain O.toSet := by
  refine ⟨O.isOpen_toSet, ?_, ?_⟩
  · have h : Bornology.IsBounded O.toSet :=
      O.isCompact_closedSet.isBounded.subset O.toSet_subset_closedSet
    exact Homogenization.Bornology.IsBounded.isBoundedDomain h
  · rw [O.toSet_eq_pi]
    exact convex_pi fun _ _ => convex_Ioo _ _

theorem isFiniteMeasure_restrict_box (O : Box d) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict O.toSet) :=
  ⟨by simpa using O.volume_ne_top.lt_top⟩

/-- A continuous function is in `L²` of the box. -/
theorem memLp_box_of_continuous (O : Box d) {f : Vec d → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict O.toSet) := by
  have := isFiniteMeasure_restrict_box O
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
  exact hC x (O.toSet_subset_closedSet hx)

/-- The restriction of a smooth function to the box, as an element of `H¹`. -/
noncomputable def smoothH1 (O : Box d) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    H1Function O.toSet :=
  H1Function.ofLib (Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    (isOpenBoundedConvexDomain_box O) (hφ.of_le (by exact_mod_cast le_top)))

@[simp] theorem smoothH1_toFun (O : Box d) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (smoothH1 O φ hφ).toFun = φ := by
  unfold smoothH1 H1Function.ofLib Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    Homogenization.H1Function.ofContDiffOnIsSobolevRegularDomain
  rfl

@[simp] theorem smoothH1_grad (O : Box d) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (smoothH1 O φ hφ).grad = fun x i => (fderiv ℝ φ x) (Pi.single i 1) := by
  unfold smoothH1 H1Function.ofLib Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    Homogenization.H1Function.ofContDiffOnIsSobolevRegularDomain
  rfl

/-- The trace of a smooth function is its restriction. -/
theorem isTrace_smooth {O : Box d} (hO : O.IsNondegenerate) (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : IsTrace O (smoothH1 O φ hφ) φ := by
  have h := isTrace_of_continuousOn hO (smoothH1 O φ hφ) (by
      rw [smoothH1_toFun]; exact hφ.continuous.continuousOn)
    (fun x _ => by rw [smoothH1_toFun]; exact hφ.differentiable (by simp) x)
    (fun x _ i => by rw [smoothH1_grad, smoothH1_toFun])
  rwa [smoothH1_toFun] at h

theorem continuous_divergence {Φ : Vec d → Vec d} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    Continuous (divergence Φ) := by
  unfold divergence
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_apply i).comp
    ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem memLp_normal_component {O : Box d} (hO : O.IsNondegenerate) {Φ : Vec d → Vec d}
    (hΦ : Continuous Φ) : MemLp (fun x => vecDot (Φ x) (O.outerNormal x)) 2 O.surface := by
  refine memLp_finsetSum _ fun i _ => ?_
  have hn : Measurable fun x : Vec d => O.outerNormal x i := by
    unfold Box.outerNormal
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
        measurable_const) measurable_const measurable_const)
  have h1 : MemLp (fun x => Φ x i) 2 O.surface :=
    O.memLp_surface_of_continuousOn hO ((continuous_apply i).comp hΦ).continuousOn 2
  refine h1.mono (h1.aestronglyMeasurable.mul hn.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hb : ‖O.outerNormal x i‖ ≤ 1 := by unfold Box.outerNormal; split_ifs <;> simp
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hb

/-- The identity of the trace with a test field in one coordinate direction. -/
theorem integral_trace_dir {O : Box d} {v : H1Function O.toSet} {h : Vec d → ℝ}
    (hv : IsTrace O v h) (i : Fin d) {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    ∫ y in O.toSet, (v.toFun y * (fderiv ℝ χ y) (Pi.single i 1) + v.grad y i * χ y) =
      ∫ y, h y * (χ y * O.outerNormal y i) ∂O.surface := by
  have key := hv.green (fun y => χ y • Pi.single i 1) (hχ.smul contDiff_const)
  have hdiv : ∀ y, divergence (fun y => χ y • (Pi.single i 1 : Vec d)) y =
      (fderiv ℝ χ y) (Pi.single i 1) := by
    intro y
    unfold divergence
    have hd := ((hχ.differentiable (by simp)) y).hasFDerivAt.smul_const (Pi.single i 1 : Vec d)
    rw [hd.fderiv]
    simp [Pi.single_apply]
  have hdot : ∀ x y : Vec d, vecDot x (χ y • (Pi.single i 1 : Vec d)) = x i * χ y := by
    intro x y
    simp [vecDot, Pi.single_apply]
  have hn : ∀ y, vecDot (χ y • (Pi.single i 1 : Vec d)) (O.outerNormal y) =
      χ y * O.outerNormal y i := by
    intro y
    simp [vecDot, Pi.single_apply]
  simpa only [hdiv, hdot, hn] using key

/-- Integrals `∫_O j · F_n` converge if `F_n → F` in `L²(O)`. -/
theorem tendsto_integral_vecDot {μ : Measure (Vec d)} {j F : Vec d → Vec d}
    {Fn : ℕ → Vec d → Vec d} (hj : ∀ i, MemLp (fun x => j x i) 2 μ)
    (hFn : ∀ n i, MemLp (fun x => Fn n x i) 2 μ) (hF : ∀ i, MemLp (fun x => F x i) 2 μ)
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun x => Fn n x i - F x i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, vecDot (j x) (Fn n x) ∂μ) atTop (𝓝 (∫ x, vecDot (j x) (F x) ∂μ)) := by
  have e : ∀ G : Vec d → Vec d, (∀ i, MemLp (fun x => G x i) 2 μ) →
      ∫ x, vecDot (j x) (G x) ∂μ = ∑ i, ∫ x, G x i * j x i ∂μ := by
    intro G hG
    have h1 : ∀ x, vecDot (j x) (G x) = ∑ i, G x i * j x i := fun x =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [h1]
    exact integral_finsetSum _ fun i _ => (hG i).integrable_mul (hj i)
  rw [e F hF]
  simp only [fun n => e (Fn n) (hFn n)]
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_integral_mul_L2 (fun n => hFn n i) (hF i) (hj i) (h i)

/-- Green's identity of the definition of the trace passes to limits in `L²`. -/
theorem green_of_tendsto {O : Box d} (hO : O.IsNondegenerate)
    {w g : Vec d → ℝ} {Dw : Vec d → Vec d} {wn gn : ℕ → Vec d → ℝ} {Dwn : ℕ → Vec d → Vec d}
    (hwn : ∀ n, MemLp (wn n) 2 (volume.restrict O.toSet))
    (hw : MemLp w 2 (volume.restrict O.toSet))
    (hDwn : ∀ n i, MemLp (fun x => Dwn n x i) 2 (volume.restrict O.toSet))
    (hDw : ∀ i, MemLp (fun x => Dw x i) 2 (volume.restrict O.toSet))
    (hgn : ∀ n, MemLp (gn n) 2 O.surface) (hg : MemLp g 2 O.surface)
    (tw : Tendsto (fun n => eLpNorm (fun x => wn n x - w x) 2 (volume.restrict O.toSet))
      atTop (𝓝 0))
    (tDw : ∀ i, Tendsto (fun n => eLpNorm (fun x => Dwn n x i - Dw x i) 2
      (volume.restrict O.toSet)) atTop (𝓝 0))
    (tg : Tendsto (fun n => eLpNorm (fun x => gn n x - g x) 2 O.surface) atTop (𝓝 0))
    {Φ : Vec d → Vec d} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hn : ∀ n, ∫ x in O.toSet, (wn n x * divergence Φ x + vecDot (Dwn n x) (Φ x)) =
      ∫ x, gn n x * vecDot (Φ x) (O.outerNormal x) ∂O.surface) :
    ∫ x in O.toSet, (w x * divergence Φ x + vecDot (Dw x) (Φ x)) =
      ∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
  have hdiv := memLp_box_of_continuous O (continuous_divergence hΦ)
  have hΦi : ∀ i, MemLp (fun x => Φ x i) 2 (volume.restrict O.toSet) := fun i =>
    memLp_box_of_continuous O ((continuous_apply i).comp hΦ.continuous)
  have split : ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), MemLp u 2 (volume.restrict O.toSet) →
      (∀ i, MemLp (fun x => Du x i) 2 (volume.restrict O.toSet)) →
      ∫ x in O.toSet, (u x * divergence Φ x + vecDot (Du x) (Φ x)) =
        (∫ x in O.toSet, u x * divergence Φ x) + ∫ x in O.toSet, vecDot (Φ x) (Du x) := by
    intro u Du hu hDu
    have i1 : Integrable (fun x => u x * divergence Φ x) (volume.restrict O.toSet) :=
      hu.integrable_mul hdiv
    have i2 : Integrable (fun x => vecDot (Du x) (Φ x)) (volume.restrict O.toSet) :=
      integrable_finsetSum _ fun i _ => (hDu i).integrable_mul (hΦi i)
    rw [integral_add i1 i2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h1 := (tendsto_integral_mul_L2 hwn hw hdiv tw).add
    (tendsto_integral_vecDot hΦi hDwn hDw tDw)
  have h2 := tendsto_integral_mul_L2 hgn hg (memLp_normal_component hO hΦ.continuous) tg
  rw [split w Dw hw hDw]
  refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
  rw [← split _ _ (hwn n) (hDwn n)]
  exact hn n

end HDHC.CellC2
