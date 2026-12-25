module

public import HDHC.Statements.Cell.TraceExists
public import HDHC.Proofs.Cell.TraceZero.Density
public import HDHC.Proofs.Cell.TraceZero.Limits

/-!
# Smooth approximation in `H¹(O)` together with the traces

Helper for `HDHC.NormalTraceGreen.Stmt` and `HDHC.TraceOperations.Stmt`. The bound of the trace,
`HDHC.TraceExists.Stmt`, is a hypothesis.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC.CellC2

variable {d : ℕ}

theorem integral_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- **Convergence of the traces.** If smooth functions converge to `v` in `H¹(O)`, their
restrictions to the boundary converge to the trace of `v` in `L²`. -/
theorem tendsto_trace (hT : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {v : H1Function O.toSet} {h : Vec d → ℝ} (hv : IsTrace O v h) {φ : ℕ → Vec d → ℝ}
    (hφ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hL : Tendsto (fun n => eLpNorm (fun x => φ n x - v.toFun x) 2 (volume.restrict O.toSet))
      atTop (𝓝 0))
    (hD : ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) -
      v.grad x i) 2 (volume.restrict O.toSet)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => φ n x - h x) 2 O.surface) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := (hT d O hO).2
  have hφs : ∀ n, MemLp (φ n) 2 O.surface := fun n =>
    O.memLp_surface_of_continuousOn hO (hφ n).continuous.continuousOn 2
  have hφL : ∀ n, MemLp (φ n) 2 (volume.restrict O.toSet) := fun n =>
    memLp_box_of_continuous O (hφ n).continuous
  have hφD : ∀ n i, MemLp (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1)) 2
      (volume.restrict O.toSet) := fun n i =>
    memLp_box_of_continuous O (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const)
  let w : ℕ → H1Function O.toSet := fun n =>
    H1Function.ofLib (v.toLib - (smoothH1 O (φ n) (hφ n)).toLib)
  have hwf : ∀ n, (w n).toFun = fun x => v.toFun x - φ n x := by
    intro n
    change (v.toLib - (smoothH1 O (φ n) (hφ n)).toLib).toFun = _
    rw [Homogenization.H1Function.sub_toFun]
    funext x
    change v.toFun x - (smoothH1 O (φ n) (hφ n)).toFun x = _
    rw [smoothH1_toFun]
  have hwg : ∀ n x i, (w n).grad x i = v.grad x i - (fderiv ℝ (φ n) x) (Pi.single i 1) := by
    intro n x i
    change (v.toLib - (smoothH1 O (φ n) (hφ n)).toLib).grad x i = _
    rw [Homogenization.H1Function.sub_grad]
    change v.grad x i - (smoothH1 O (φ n) (hφ n)).grad x i = _
    rw [smoothH1_grad]
  have hw : ∀ n, IsTrace O (w n) fun x => h x - φ n x := by
    intro n
    refine ⟨hv.memL2.sub (hφs n), fun Φ hΦ => ?_⟩
    have hdiv := memLp_box_of_continuous O (continuous_divergence hΦ)
    have hΦi : ∀ i, MemLp (fun x => Φ x i) 2 (volume.restrict O.toSet) := fun i =>
      memLp_box_of_continuous O ((continuous_apply i).comp hΦ.continuous)
    have hint : ∀ u : H1Function O.toSet, Integrable
        (fun x => u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x))
        (volume.restrict O.toSet) := fun u =>
      (u.memL2.integrable_mul hdiv).add
        (integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (hΦi i))
    have hn := memLp_normal_component hO hΦ.continuous
    have i1 : Integrable (fun x => h x * vecDot (Φ x) (O.outerNormal x)) O.surface :=
      hv.memL2.integrable_mul hn
    have i2 : Integrable (fun x => φ n x * vecDot (Φ x) (O.outerNormal x)) O.surface :=
      (hφs n).integrable_mul hn
    have e1 : ∀ x, (w n).toFun x * divergence Φ x + vecDot ((w n).grad x) (Φ x) =
        (v.toFun x * divergence Φ x + vecDot (v.grad x) (Φ x)) -
          ((smoothH1 O (φ n) (hφ n)).toFun x * divergence Φ x +
            vecDot ((smoothH1 O (φ n) (hφ n)).grad x) (Φ x)) := by
      intro x
      have e2 : vecDot ((w n).grad x) (Φ x) =
          vecDot (v.grad x) (Φ x) - vecDot ((smoothH1 O (φ n) (hφ n)).grad x) (Φ x) := by
        unfold vecDot
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hwg, smoothH1_grad]
        ring
      rw [e2, hwf, smoothH1_toFun]
      ring
    simp only [e1, sub_mul]
    rw [integral_sub (hint _) (hint _), integral_sub i1 i2, hv.green Φ hΦ,
      (isTrace_smooth hO (φ n) (hφ n)).green Φ hΦ]
  -- the bound of the trace for the differences
  set A : ℕ → ℝ := fun n =>
    (eLpNorm (fun x => φ n x - v.toFun x) 2 (volume.restrict O.toSet)).toReal ^ 2 with hA
  set B : ℕ → ℝ := fun n => ∑ i, (eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) -
    v.grad x i) 2 (volume.restrict O.toSet)).toReal ^ 2 with hB
  have hA0 : Tendsto A atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL).pow 2
    simpa [hA, Function.comp_def] using this
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hD i)).pow 2
    simpa [hB, Function.comp_def] using this
  have hbound : ∀ n, ∫ x, (h x - φ n x) ^ 2 ∂O.surface ≤ c * (A n + B n) := by
    intro n
    have key := hc (w n) _ (hw n) 1 one_pos le_rfl
    rw [inv_one, one_mul, one_mul] at key
    have a : ∫ x in O.toSet, (w n).toFun x ^ 2 = A n := by
      have : (w n).toFun = fun x => -(φ n x - v.toFun x) := by
        rw [hwf]; funext x; ring
      rw [this]
      simp only [neg_sq]
      exact integral_sq_eq_eLpNorm_sq ((hφL n).sub v.memL2)
    have b : ∫ x in O.toSet, vecNormSq ((w n).grad x) = B n := by
      have e : ∀ x, vecNormSq ((w n).grad x) =
          ∑ i, ((fderiv ℝ (φ n) x) (Pi.single i 1) - v.grad x i) ^ 2 := by
        intro x
        unfold vecNormSq vecDot
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hwg]; ring
      have hm : ∀ i, MemLp (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - v.grad x i) 2
          (volume.restrict O.toSet) := fun i => (hφD n i).sub (v.gradMemL2 i)
      simp only [e]
      rw [integral_finsetSum _ fun i _ => (hm i).integrable_sq]
      exact Finset.sum_congr rfl fun i _ => integral_sq_eq_eLpNorm_sq (hm i)
    rwa [a, b] at key
  have h0 : Tendsto (fun n => ∫ x, (h x - φ n x) ^ 2 ∂O.surface) atTop (𝓝 0) := by
    have := (hA0.add hB0).const_mul c
    rw [add_zero, mul_zero] at this
    exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) hbound this
  have h1 : ∀ n, eLpNorm (fun x => φ n x - h x) 2 O.surface =
      ENNReal.ofReal √(∫ x, (h x - φ n x) ^ 2 ∂O.surface) := by
    intro n
    have hm : MemLp (fun x => φ n x - h x) 2 O.surface := (hφs n).sub hv.memL2
    have : ∫ x, (h x - φ n x) ^ 2 ∂O.surface = ∫ x, (φ n x - h x) ^ 2 ∂O.surface :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [this, integral_sq_eq_eLpNorm_sq hm, Real.sqrt_sq ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  simp only [h1]
  simpa using ENNReal.tendsto_ofReal h0.sqrt

/-- Every `u ∈ H¹(O)` with trace `g` is the limit of smooth functions in `H¹(O)` whose
restrictions to the boundary tend to `g` in `L²`. -/
theorem exists_smooth_approx_trace (hT : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {u : H1Function O.toSet} {g : Vec d → ℝ} (hu : IsTrace O u g) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u.toFun x) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - u.grad x i) 2
        (volume.restrict O.toSet)) atTop (𝓝 0)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 O.surface) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hL, hD⟩ := exists_smooth_approx O hO u
  exact ⟨φ, hφ, hL, hD, tendsto_trace hT hO hu hφ hL hD⟩

end HDHC.CellC2
