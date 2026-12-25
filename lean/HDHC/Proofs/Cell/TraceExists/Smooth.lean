module

public import HDHC.Statements.Cell.CheckTools
public import Homogenization.Sobolev.CubeEmbedding.Extension

/-!
# Smooth approximation in `H¹` of a box

Used for the target `HDHC.TraceExists.Stmt`. Every `u ∈ H¹(O)` is a limit in `H¹(O)` of smooth
functions on `ℝ^d` (from `CoarseGraining`, convex smoothing). A smooth function as an element of
`H¹(O)` is `H1Function.ofSmooth`, and its trace is `isTrace_ofSmooth`
(`Statements/Cell/CheckTools.lean`).
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HDHC.TraceBasic

variable {d : ℕ}

/-- Every `u ∈ H¹(O)` is the limit in `H¹(O)` of smooth functions on `ℝ^d`. -/
theorem exists_smooth_approx {O : Box d} (hO : O.IsNondegenerate) (u : H1Function O.toSet) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u.toFun x) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - u.grad x i) 2
        (volume.restrict O.toSet)) atTop (𝓝 0) := by
  have hU := (O.domain hO).isDomain
  change Homogenization.IsOpenBoundedConvexDomain O.toSet at hU
  set c : Vec d := fun i => (O.lo i + O.hi i) / 2 with hc
  have hcm : c ∈ O.toSet := fun i => by
    have := hO i
    constructor <;> simp only [hc] <;> linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 O.isOpen_toSet c hcm
  have hr : 0 < ε / 2 := by positivity
  have hb : Metric.closedBall c (ε / 2) ⊆ O.toSet :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  set ψ := Homogenization.H1Function.convexApproxSmoothH1 hU u.toLib c hr with hψ
  have hrep : ∀ n, (ψ n).toFun = _ :=
    Homogenization.H1Function.convexApproxSmoothH1_toFun hU u.toLib c hr
  have hsm : ∀ n, ContDiff ℝ ∞ (ψ n).toFun := fun n => by
    rw [hrep n]
    exact Homogenization.contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet
      (Homogenization.isConvexApproxKernel_unitConvexApproxKernel (d := d))
      (by norm_num : (1 : ENNReal) ≤ 2) u.memL2 hr
      (Homogenization.H1Function.unitConvexApproxScale_pos_meanZero n)
  have hgr : ∀ n x i, (ψ n).grad x i = (fderiv ℝ (ψ n).toFun x) (Pi.single i 1) := by
    intro n x i
    rw [hrep n, hψ, Homogenization.H1Function.convexApproxSmoothH1_grad]
    rfl
  refine ⟨fun n => (ψ n).toFun, hsm,
    Homogenization.tendsto_eLpNorm_convexApproxSmoothH1 hU u.toLib hr hb, fun i => ?_⟩
  refine (Homogenization.tendsto_eLpNorm_grad_convexApproxSmoothH1 hU u.toLib hr hb i).congr
    fun n => ?_
  simp only [← hψ, hgr]
  rfl

end HDHC.TraceBasic
