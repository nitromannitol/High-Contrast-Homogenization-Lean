module

public import HDHC.Statements.Cell.CheckTools
public import Homogenization.Sobolev.Foundations.PoincareMeanZero
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Smooth approximation in `H¹` of a box, and limits of integrals in `L²`

Helper file of `HDHC.BoxPoincare.proof_of`. The smooth approximation is that of the library
(`Homogenization.H1Function.convexApproxSmoothH1`), stated for our `H¹` on a box.
-/

public section

open MeasureTheory Filter Topology

namespace HDHC

namespace BoxPoincare

variable {d : ℕ}

/-- Every `u ∈ H¹(O)` is the limit in `H¹(O)` of functions that are smooth on `ℝ^d`. -/
theorem exists_smooth_approx {O : Box d} (hO : O.IsNondegenerate) (u : H1Function O.toSet) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u.toFun x) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x (Pi.single i 1) - u.grad x i) 2
        (volume.restrict O.toSet)) atTop (𝓝 0) := by
  have hU : Homogenization.IsOpenBoundedConvexDomain O.toSet := (O.domain hO).isDomain
  obtain ⟨x0, hx0⟩ := (O.domain hO).nonempty
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (O.isOpen_toSet.mem_nhds hx0)
  set v := u.toLib
  set ψ := Homogenization.H1Function.convexApproxSmoothH1 (U := O.toSet) hU v x0 hr with hψ
  have h1 := Homogenization.H1Function.tendsto_convexApproxSmoothH1_toScalarL2
    (U := O.toSet) hU v hball hr
  have h2 := Homogenization.H1Function.tendsto_convexApproxSmoothH1_gradCoordToScalarL2
    (U := O.toSet) hU v hball hr
  refine ⟨fun n => (ψ n).toFun, fun n => ?_, ?_, fun i => ?_⟩
  · exact Homogenization.contDiff_convexApproxSmoothRepresentative
      (p := 2) hU.isOpen.measurableSet
      (Homogenization.isConvexApproxKernel_unitConvexApproxKernel (d := d)) (by norm_num)
      v.memL2 hr (Homogenization.H1Function.unitConvexApproxScale_pos_meanZero n)
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (ψ n).toFun) (fun n => (ψ n).memL2)
      v.toFun v.memL2).1 h1
  · have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n x => (ψ n).grad x i)
      (fun n => (ψ n).grad_memL2 i) (fun x => v.grad x i) (v.grad_memL2 i)).1 (h2 i)
    refine h3.congr fun n => ?_
    have h4 := Homogenization.H1Function.convexApproxSmoothH1_grad (U := O.toSet) hU v x0 hr n
    have h5 := Homogenization.H1Function.convexApproxSmoothH1_toFun (U := O.toSet) hU v x0 hr n
    refine congrArg (fun f => eLpNorm f 2 (volume.restrict O.toSet)) (funext fun x => ?_)
    simp only [Pi.sub_apply]
    rw [hψ, h4]
    change _ = fderiv ℝ ((Homogenization.H1Function.convexApproxSmoothH1
      (U := O.toSet) hU v x0 hr n :
      Vec d → ℝ)) x (Pi.single i 1) - _
    rw [h5]
    rfl

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {f₀ g : α → ℝ}

private theorem tendsto_toLp (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 h

private theorem inner_toLp {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `∫ f_n g → ∫ f g` if `f_n → f` in `L²` and `g ∈ L²`. -/
theorem tendsto_integral_mul_of_L2 (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0))
    (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  have h1 := (tendsto_toLp hf hf₀ h).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := hg.toLp g) (f := atTop))
  simpa only [inner_toLp] using h1

/-- `∫ f_n² → ∫ f²` if `f_n → f` in `L²`. -/
theorem tendsto_integral_sq_of_L2 (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f₀ x ^ 2 ∂μ)) := by
  have h1 := (tendsto_toLp hf hf₀ h).inner (𝕜 := ℝ) (tendsto_toLp hf hf₀ h)
  simp only [inner_toLp] at h1
  simpa only [sq] using h1

/-- `L²` convergence survives the subtraction of convergent constants. -/
theorem tendsto_eLpNorm_sub_const [IsFiniteMeasure μ] (hf : ∀ n, MemLp (f n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => eLpNorm (fun x => (f n x - c n) - (f₀ x - c₀)) 2 μ) atTop (𝓝 0) := by
  have h1 := (tendsto_toLp hf hf₀ h)
  have h2 : Tendsto (fun n => (Lp.const 2 μ) (c n)) atTop (𝓝 ((Lp.const 2 μ) c₀)) :=
    ((Lp.constL 2 μ ℝ).continuous.tendsto c₀).comp hc
  have h3 := h1.sub h2
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n x => f n x - c n)
    (fun n => (hf n).sub (memLp_const (c n))) (fun x => f₀ x - c₀)
    (hf₀.sub (memLp_const c₀))).1 h3

end BoxPoincare

end HDHC
