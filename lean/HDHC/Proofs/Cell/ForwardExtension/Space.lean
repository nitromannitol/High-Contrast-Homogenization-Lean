module

public import HDHC.Bridge.Basic
public import Homogenization.Sobolev.Foundations.H1Graph.Graph
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# `H¹(U)` as a separable Hilbert space

Helper for `HDHC.ForwardExtension.Stmt`. The space is the closed graph of the weak gradient in
`L²(U) × L²(U; ℝ^d)`, from the library `Homogenization`. `C3.val` reads a point as an `H1Function`
and `C3.toSpace` goes back; both are inverse almost everywhere.
-/

public section

open MeasureTheory

namespace HDHC.C3

variable {d : ℕ} {U : Set (Vec d)}

/-- The graph of the weak gradient, with the Hilbert norm of the product. -/
@[expose] noncomputable def graph (U : Set (Vec d)) : ClosedSubmodule ℝ
    (WithLp 2 (Homogenization.ScalarL2 U × Homogenization.HilbertVectorL2 U)) :=
  (Homogenization.h1GraphClosedSubmodule (U := U)).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

/-- `H¹(U)` with the norm `‖u‖² + ‖∇u‖²`. -/
abbrev H1Space (U : Set (Vec d)) : Type := (graph U).toSubmodule

instance : CompleteSpace (H1Space U) := (graph U).isClosed.completeSpace_coe

instance : TopologicalSpace.SeparableSpace (H1Space U) := by
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨one_le_two⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- The function of a point of `H¹`. -/
noncomputable def val (z : H1Space U) : H1Function U :=
  H1Function.ofLib (Homogenization.toH1FunctionOfMemH1Graph (WithLp.ofLp z.1) z.2)

theorem val_toFun (z : H1Space U) : (val z).toFun = ⇑z.1.fst := by rfl

theorem val_grad_ae (z : H1Space U) :
    (val z).grad =ᵐ[volume.restrict U] fun x => (z.1.snd x).toVec :=
  Homogenization.coeFn_hilbertVectorL2ToVectorL2 (U := U) (WithLp.ofLp z.1).2

/-- The point of `H¹` of a function. -/
noncomputable def toSpace (u : H1Function U) : H1Space U :=
  ⟨WithLp.toLp 2 (u.toLib.toScalarL2, u.toLib.gradToHilbertVectorL2),
    Homogenization.h1_pair_mem_h1GraphClosedSubmodule u.toLib⟩

theorem val_toSpace_toFun (u : H1Function U) :
    (val (toSpace u)).toFun =ᵐ[volume.restrict U] u.toFun := by
  rw [val_toFun]
  exact u.toLib.coeFn_toScalarL2

private theorem toSpace_snd_ae (u : H1Function U) :
    ∀ᵐ x ∂volume.restrict U, ((toSpace u).1.snd x).toVec = u.grad x := by
  filter_upwards [u.toLib.coeFn_gradToHilbertVectorL2] with x hx
  change (u.toLib.gradToHilbertVectorL2 x).toVec = u.grad x
  rw [hx]
  rfl

theorem val_toSpace_grad (u : H1Function U) :
    (val (toSpace u)).grad =ᵐ[volume.restrict U] u.grad := by
  filter_upwards [val_grad_ae (toSpace u), toSpace_snd_ae u] with x h1 h2
  rw [h1, h2]

theorem toSpace_val (z : H1Space U) : toSpace (val z) = z := by
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · refine Lp.ext ?_
    exact (val z).toLib.coeFn_toScalarL2.trans (by rfl)
  · refine Lp.ext ?_
    filter_upwards [(val z).toLib.coeFn_gradToHilbertVectorL2, val_grad_ae z] with x h1 h2
    change (val z).toLib.gradToHilbertVectorL2 x = z.1.snd x
    rw [h1]
    change Homogenization.HilbertVec.ofVec ((val z).grad x) = z.1.snd x
    rw [h2]

theorem toSpace_congr {u v : H1Function U} (h1 : u.toFun =ᵐ[volume.restrict U] v.toFun)
    (h2 : u.grad =ᵐ[volume.restrict U] v.grad) : toSpace u = toSpace v := by
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · refine Lp.ext ?_
    exact u.toLib.coeFn_toScalarL2.trans (h1.trans v.toLib.coeFn_toScalarL2.symm)
  · refine Lp.ext ?_
    filter_upwards [u.toLib.coeFn_gradToHilbertVectorL2, v.toLib.coeFn_gradToHilbertVectorL2,
      h2] with x hu hv h
    change u.toLib.gradToHilbertVectorL2 x = v.toLib.gradToHilbertVectorL2 x
    rw [hu, hv]
    exact congrArg Homogenization.HilbertVec.ofVec h

theorem val_add_toFun (z w : H1Space U) : (val (z + w)).toFun =ᵐ[volume.restrict U]
    fun x => (val z).toFun x + (val w).toFun x :=
  Lp.coeFn_add z.1.fst w.1.fst

theorem val_add_grad (z w : H1Space U) : (val (z + w)).grad =ᵐ[volume.restrict U]
    fun x => (val z).grad x + (val w).grad x := by
  filter_upwards [val_grad_ae (z + w), val_grad_ae z, val_grad_ae w,
    Lp.coeFn_add z.1.snd w.1.snd] with x h h1 h2 h3
  rw [h, h1, h2]
  change ((z.1.snd + w.1.snd :) x).toVec = _
  rw [h3]
  rfl

theorem val_smul_toFun (c : ℝ) (z : H1Space U) : (val (c • z)).toFun =ᵐ[volume.restrict U]
    fun x => c * (val z).toFun x :=
  Lp.coeFn_smul c z.1.fst

theorem val_smul_grad (c : ℝ) (z : H1Space U) : (val (c • z)).grad =ᵐ[volume.restrict U]
    fun x => c • (val z).grad x := by
  filter_upwards [val_grad_ae (c • z), val_grad_ae z, Lp.coeFn_smul c z.1.snd] with x h h1 h3
  rw [h, h1]
  change ((c • z.1.snd :) x).toVec = _
  rw [h3]
  rfl

private theorem norm_sq_Lp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Vec d)} (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)

theorem norm_sq_eq (z : H1Space U) : ‖z‖ ^ 2 =
    (∫ x in U, (val z).toFun x ^ 2) + ∫ x in U, vecNormSq ((val z).grad x) := by
  change ‖z.1‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_Lp, norm_sq_Lp]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [val_toFun, Real.norm_eq_abs, sq_abs]
  · refine integral_congr_ae ?_
    filter_upwards [val_grad_ae z] with x h
    rw [h, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, vecNormSq, vecDot, ← sq]

end HDHC.C3
