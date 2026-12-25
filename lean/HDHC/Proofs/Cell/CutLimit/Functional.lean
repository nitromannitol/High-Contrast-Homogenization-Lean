module

public import HDHC.Proofs.Cell.CutLimit.Traces
public import Homogenization.Sobolev.Foundations.H1Graph.Graph
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# A functional that vanishes on the functions with zero trace on the cut

The step of (3.7) that replaces the weak limits: in the Hilbert space `H¹(O)` the functional is, up
to any `η`, a pairing with the trace on `Γ` (`ContinuousLinearMap.orthogonal_ker`).
-/

public section

open MeasureTheory Set Homogenization
open scoped InnerProductSpace

namespace HDHC.C6

variable {d : ℕ}

/-- `H¹(U)` as a Hilbert space: the closed graph of the weak gradient. -/
@[expose] noncomputable def h1Space (U : Set (HDHC.Vec d)) :
    Submodule ℝ (WithLp 2 (ScalarL2 U × HilbertVectorL2 U)) :=
  ((h1GraphClosedSubmodule (U := U)).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 U)
      (HilbertVectorL2 U)).toContinuousLinearMap).toSubmodule

instance (U : Set (HDHC.Vec d)) : CompleteSpace (h1Space U) :=
  ((h1GraphClosedSubmodule (U := U)).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 U)
      (HilbertVectorL2 U)).toContinuousLinearMap).isClosed.completeSpace_coe

variable {U : Set (HDHC.Vec d)}

/-- The function of a point of the graph. -/
@[expose] noncomputable def h1Fun (z : h1Space U) : HDHC.H1Function U :=
  HDHC.H1Function.ofLib (toH1FunctionOfMemH1Graph
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 U) (HilbertVectorL2 U) z.1) z.2)

theorem h1Fun_toFun (z : h1Space U) :
    (h1Fun z).toFun = fun x => (z.1.fst : HDHC.Vec d → ℝ) x :=
  rfl

theorem h1Fun_grad (z : h1Space U) : ∀ᵐ x ∂volume.restrict U,
    (h1Fun z).grad x = HilbertVec.toVec ((z.1.snd : HDHC.Vec d → HilbertVec d) x) := by
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (U := U) (f := z.1.snd)] with x hx
  exact hx

theorem h1Fun_comb (c : Bool → ℝ) (z : Bool → h1Space U) (w : h1Space U)
    (hw : w.1 = c true • (z true).1 + c false • (z false).1) :
    (h1Fun w).toFun =ᵐ[volume.restrict U]
        (fun x => ∑ b, c b * (h1Fun (z b)).toFun x) ∧
      (h1Fun w).grad =ᵐ[volume.restrict U]
        fun x => ∑ b, c b • (h1Fun (z b)).grad x := by
  have e1 : w.1.fst = c true • (z true).1.fst + c false • (z false).1.fst := by
    rw [hw]
    rfl
  have e2 : w.1.snd = c true • (z true).1.snd + c false • (z false).1.snd := by
    rw [hw]
    rfl
  constructor
  · rw [h1Fun_toFun, e1]
    filter_upwards [Lp.coeFn_add (c true • (z true).1.fst) (c false • (z false).1.fst),
      Lp.coeFn_smul (c true) (z true).1.fst, Lp.coeFn_smul (c false) (z false).1.fst]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Fintype.sum_bool]
    rfl
  · have h4 : ∀ᵐ x ∂volume.restrict U, (w.1.snd : HDHC.Vec d → HilbertVec d) x =
        c true • ((z true).1.snd : HDHC.Vec d → HilbertVec d) x +
          c false • ((z false).1.snd : HDHC.Vec d → HilbertVec d) x := by
      rw [e2]
      filter_upwards [Lp.coeFn_add (c true • (z true).1.snd) (c false • (z false).1.snd),
        Lp.coeFn_smul (c true) (z true).1.snd, Lp.coeFn_smul (c false) (z false).1.snd]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
      rfl
    filter_upwards [h4, h1Fun_grad w, h1Fun_grad (z true), h1Fun_grad (z false)]
      with x h0 h1 h2 h3
    rw [h1, h0, Fintype.sum_bool, h2, h3]
    rfl

/-- The norm of the graph is the norm of `H¹`. -/
theorem h1Fun_norm (z : h1Space U) :
    (∫ x in U, (h1Fun z).toFun x ^ 2) + (∫ x in U, HDHC.vecNormSq ((h1Fun z).grad x)) =
      ‖z‖ ^ 2 := by
  have e : ‖z‖ ^ 2 = ‖z.1.fst‖ ^ 2 + ‖z.1.snd‖ ^ 2 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have e1 : ∫ x in U, (h1Fun z).toFun x ^ 2 = ‖z.1.fst‖ ^ 2 := by
    rw [norm_Lp_sq z.1.fst, h1Fun_toFun]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = ‖(z.1.fst : HDHC.Vec d → ℝ) x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have e2 : ∫ x in U, HDHC.vecNormSq ((h1Fun z).grad x) = ‖z.1.snd‖ ^ 2 := by
    rw [norm_Lp_sq z.1.snd]
    refine integral_congr_ae ((h1Fun_grad z).mono fun x hx => ?_)
    change HDHC.vecNormSq ((h1Fun z).grad x) = ‖(z.1.snd : HDHC.Vec d → HilbertVec d) x‖ ^ 2
    rw [hx, EuclideanSpace.real_norm_sq_eq]
    simp only [HDHC.vecNormSq, HDHC.vecDot, sq]
  rw [e, e1, e2]

/-- Every function of `H¹(U)` is a point of the graph. -/
theorem exists_h1Fun (u : HDHC.H1Function U) : ∃ z : h1Space U,
    (h1Fun z).toFun =ᵐ[volume.restrict U] u.toFun ∧
      (h1Fun z).grad =ᵐ[volume.restrict U] u.grad := by
  set p := (u.toLib.toScalarL2, u.toLib.gradToHilbertVectorL2) with hp
  have hz : WithLp.toLp 2 p ∈ h1Space U := h1_pair_mem_h1GraphClosedSubmodule u.toLib
  refine ⟨⟨WithLp.toLp 2 p, hz⟩, ?_, ?_⟩
  · rw [h1Fun_toFun]
    exact u.toLib.coeFn_toScalarL2
  · have h3 : ∀ᵐ x ∂volume.restrict U,
        (u.toLib.gradToHilbertVectorL2 : HDHC.Vec d → HilbertVec d) x =
          hilbertifyVecField u.grad x := u.toLib.coeFn_gradToHilbertVectorL2
    filter_upwards [h1Fun_grad ⟨WithLp.toLp 2 p, hz⟩, h3] with x hx h4
    rw [hx]
    change HilbertVec.toVec ((u.toLib.gradToHilbertVectorL2 : HDHC.Vec d → HilbertVec d) x) = _
    rw [h4]
    rfl

/-- The trace, as a bounded linear map from the graph into `L²` of a part of the boundary. -/
theorem exists_traceOp (hTE : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {g : h1Space O.toSet → HDHC.Vec d → ℝ} (hg : ∀ z, IsTrace O (h1Fun z) (g z))
    (μ : Measure (HDHC.Vec d)) (hμ : μ ≤ O.surface) :
    ∃ T : h1Space O.toSet →L[ℝ] Lp ℝ 2 μ, ∀ z, T z =ᵐ[μ] g z := by
  have hsum : ∀ (c : Bool → ℝ) (z : Bool → h1Space O.toSet) (w : h1Space O.toSet),
      w.1 = c true • (z true).1 + c false • (z false).1 →
        g w =ᵐ[O.surface] fun y => ∑ b, c b * g (z b) y := by
    intro c z w hw
    obtain ⟨W, W1, W2⟩ := exists_h1_sum Finset.univ c fun b => h1Fun (z b)
    have htr := isTrace_sum hO Finset.univ c (fun b _ => hg (z b)) W1 W2
    obtain ⟨h1, h2⟩ := h1Fun_comb c z w hw
    exact trace_ae_eq hTE hO (hg w) htr (by rw [W1]; exact h1) (by rw [W2]; exact h2)
  have hadd : ∀ z w, g (z + w) =ᵐ[O.surface] fun y => g z y + g w y := by
    intro z w
    have h := hsum (fun _ => 1) (fun b => cond b z w) (z + w) (by
      change z.1 + w.1 = (1 : ℝ) • z.1 + (1 : ℝ) • w.1
      rw [one_smul, one_smul])
    filter_upwards [h] with y hy
    rw [hy, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, one_mul]
  have hsmul : ∀ (s : ℝ) z, g (s • z) =ᵐ[O.surface] fun y => s * g z y := by
    intro s z
    have h := hsum (fun b => cond b s 0) (fun _ => z) (s • z) (by
      change s • z.1 = s • z.1 + (0 : ℝ) • z.1
      rw [zero_smul, add_zero])
    filter_upwards [h] with y hy
    rw [hy, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, zero_mul, add_zero]
  have hm : ∀ z, MemLp (g z) 2 μ := fun z => (hg z).memL2.mono_measure hμ
  have hac : μ ≪ O.surface := Measure.absolutelyContinuous_of_le hμ
  obtain ⟨c, hc⟩ := (hTE d O hO).2
  have hbound : ∀ z : h1Space O.toSet, ∫ y, g z y ^ 2 ∂O.surface ≤ max c 0 * ‖z‖ ^ 2 := by
    intro z
    have h := hc (h1Fun z) (g z) (hg z) 1 one_pos le_rfl
    rw [inv_one, one_mul, one_mul, h1Fun_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  let L : h1Space O.toSet →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun z => (hm z).toLp (g z)
      map_add' := fun z w => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hac.ae_le (hadd z w))
      map_smul' := fun s z => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hac.ae_le (hsmul s z)) }
  have hb : ∀ z, ‖L z‖ ≤ √(max c 0) * ‖z‖ := by
    intro z
    have h1 : ‖L z‖ ^ 2 ≤ max c 0 * ‖z‖ ^ 2 := by
      change ‖(hm z).toLp (g z)‖ ^ 2 ≤ _
      rw [norm_toLp_sq]
      refine le_trans ?_ (hbound z)
      have e : ∀ y, ‖g z y‖ ^ 2 = g z y ^ 2 := fun y => by rw [Real.norm_eq_abs, sq_abs]
      simp only [e]
      exact integral_mono_measure hμ (ae_of_all _ fun _ => sq_nonneg _)
        (hg z).memL2.integrable_sq
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (le_max_right _ _),
      Real.sqrt_sq (norm_nonneg _)] at h2
  exact ⟨L.mkContinuous _ hb, fun z => (hm z).coeFn_toLp⟩

/-- The Riesz representative of a functional that vanishes on the kernel of `T` is, up to `η`, in
the range of the adjoint of `T`. -/
theorem exists_dual {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (l : E →L[ℝ] ℝ) (h : ∀ x, T x = 0 → l x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ Ξ : ℝ, 0 ≤ Ξ ∧ ∀ x, |l x| ≤ η * ‖x‖ + Ξ * ‖T x‖ := by
  set v := (InnerProductSpace.toDual ℝ E).symm l with hv
  have hvl : ∀ x, ⟪v, x⟫_ℝ = l x := fun x => by rw [hv, InnerProductSpace.toDual_symm_apply]
  have hvk : v ∈ (T.ker)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun x hx => ?_
    rw [real_inner_comm, hvl]
    exact h x hx
  rw [ContinuousLinearMap.orthogonal_ker] at hvk
  obtain ⟨w, ⟨ξ, hξ⟩, hdist⟩ := Metric.mem_closure_iff.1 hvk η hη
  refine ⟨‖ξ‖, norm_nonneg _, fun x => ?_⟩
  have hw : ⟪w, x⟫_ℝ = ⟪ξ, T x⟫_ℝ := by
    rw [← hξ]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have e : l x = ⟪v - w, x⟫_ℝ + ⟪ξ, T x⟫_ℝ := by
    rw [inner_sub_left, hw, hvl]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm _ _))
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← dist_eq_norm]
  exact hdist.le

/-- The functional `z ↦ ∫_{∂O} r g_z - ∫_O J · ∇u_z` is bounded and linear. -/
theorem exists_functional {O : Box d} {g : h1Space O.toSet → HDHC.Vec d → ℝ}
    (T : h1Space O.toSet →L[ℝ] Lp ℝ 2 O.surface) (hT : ∀ z, T z =ᵐ[O.surface] g z)
    {r : HDHC.Vec d → ℝ} (hr : MemLp r 2 O.surface) {J : HDHC.Vec d → HDHC.Vec d}
    (hJ : ∀ i, MemLp (fun x => J x i) 2 (volume.restrict O.toSet)) :
    ∃ l : h1Space O.toSet →L[ℝ] ℝ, ∀ z, l z = (∫ y, r y * g z y ∂O.surface) -
      ∫ x in O.toSet, HDHC.vecDot (J x) ((h1Fun z).grad x) := by
  have hJv : MemVectorL2 O.toSet J := memLp_pi_iff.2 hJ
  let snd : h1Space O.toSet →L[ℝ] HilbertVectorL2 O.toSet :=
    (WithLp.sndL (p := 2) (𝕜 := ℝ) (α := ScalarL2 O.toSet)
      (β := HilbertVectorL2 O.toSet)).comp (h1Space O.toSet).subtypeL
  refine ⟨(innerSL ℝ (hr.toLp r)).comp T -
    (innerSL ℝ (toHilbertVectorL2OfVecField hJv)).comp snd, fun z => ?_⟩
  change ⟪hr.toLp r, T z⟫_ℝ - ⟪toHilbertVectorL2OfVecField hJv, z.1.snd⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hr.coeFn_toLp, hT z] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_toHilbertVectorL2OfVecField hJv, h1Fun_grad z] with x h1 h2
    rw [h1, h2, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl

theorem exists_approx (hTE : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    (Γ : Set (HDHC.Vec d)) {r : HDHC.Vec d → ℝ} (hr : MemLp r 2 O.surface)
    {J : HDHC.Vec d → HDHC.Vec d} (hJ : ∀ i, MemLp (fun x => J x i) 2 (volume.restrict O.toSet))
    (vanish : ∀ (u : HDHC.H1Function O.toSet) (g : HDHC.Vec d → ℝ), IsTrace O u g →
      g =ᵐ[O.surface.restrict Γ] 0 →
        ∫ y, r y * g y ∂O.surface = ∫ x in O.toSet, HDHC.vecDot (J x) (u.grad x))
    {η : ℝ} (hη : 0 < η) :
    ∃ Ξ : ℝ, 0 ≤ Ξ ∧ ∀ (u : HDHC.H1Function O.toSet) (g : HDHC.Vec d → ℝ), IsTrace O u g →
      |(∫ y, r y * g y ∂O.surface) - ∫ x in O.toSet, HDHC.vecDot (J x) (u.grad x)| ≤
        η * √((∫ x in O.toSet, u.toFun x ^ 2) +
            ∫ x in O.toSet, HDHC.vecNormSq (u.grad x)) +
          Ξ * √(∫ y, g y ^ 2 ∂O.surface.restrict Γ) := by
  choose g hg using fun z : h1Space O.toSet => (hTE d O hO).1 (h1Fun z)
  obtain ⟨T, hT⟩ := exists_traceOp hTE hO hg O.surface le_rfl
  obtain ⟨TΓ, hTΓ⟩ := exists_traceOp hTE hO hg (O.surface.restrict Γ) Measure.restrict_le_self
  obtain ⟨l, hl⟩ := exists_functional T hT hr hJ
  have hker : ∀ z, TΓ z = 0 → l z = 0 := by
    intro z hz
    have hz0 : g z =ᵐ[O.surface.restrict Γ] 0 := by
      filter_upwards [hTΓ z, Lp.coeFn_zero ℝ 2 (O.surface.restrict Γ)] with y h2 h3
      rw [← h2, hz, h3]
    rw [hl, vanish (h1Fun z) (g z) (hg z) hz0, sub_self]
  obtain ⟨Ξ, hΞ, hb⟩ := exists_dual TΓ l hker hη
  refine ⟨Ξ, hΞ, fun u gu hgu => ?_⟩
  obtain ⟨z, h1, h2⟩ := exists_h1Fun u
  have htr : g z =ᵐ[O.surface] gu := trace_ae_eq hTE hO (hg z) hgu h1 h2
  have e1 : ∫ y, r y * gu y ∂O.surface = ∫ y, r y * g z y ∂O.surface :=
    integral_congr_ae (htr.mono fun y hy => by simp only [hy])
  have e2 : ∫ x in O.toSet, HDHC.vecDot (J x) (u.grad x) =
      ∫ x in O.toSet, HDHC.vecDot (J x) ((h1Fun z).grad x) :=
    integral_congr_ae (h2.mono fun x hx => by simp only [hx])
  have e3 : ‖z‖ = √((∫ x in O.toSet, u.toFun x ^ 2) +
      ∫ x in O.toSet, HDHC.vecNormSq (u.grad x)) := by
    have e4 : ∫ x in O.toSet, u.toFun x ^ 2 = ∫ x in O.toSet, (h1Fun z).toFun x ^ 2 :=
      integral_congr_ae (h1.mono fun x hx => by simp only [hx])
    have e5 : ∫ x in O.toSet, HDHC.vecNormSq (u.grad x) =
        ∫ x in O.toSet, HDHC.vecNormSq ((h1Fun z).grad x) :=
      integral_congr_ae (h2.mono fun x hx => by simp only [hx])
    rw [e4, e5, h1Fun_norm, Real.sqrt_sq (norm_nonneg _)]
  have e6 : ‖TΓ z‖ = √(∫ y, gu y ^ 2 ∂O.surface.restrict Γ) := by
    have h3 : (TΓ z : HDHC.Vec d → ℝ) =ᵐ[O.surface.restrict Γ] gu :=
      (hTΓ z).trans (ae_restrict_of_ae htr)
    have h4 : ‖TΓ z‖ ^ 2 = ∫ y, gu y ^ 2 ∂O.surface.restrict Γ := by
      rw [norm_Lp_sq]
      refine integral_congr_ae (h3.mono fun y hy => ?_)
      change ‖(TΓ z : HDHC.Vec d → ℝ) y‖ ^ 2 = _
      rw [hy, Real.norm_eq_abs, sq_abs]
    rw [← h4, Real.sqrt_sq (norm_nonneg _)]
  rw [e1, e2, ← hl, ← e3, ← e6]
  exact hb z

end HDHC.C6
