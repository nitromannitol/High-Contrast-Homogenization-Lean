module

public import HDHC.Proofs.Cell.ForwardExtension.Space
public import HDHC.Proofs.Cell.ForwardExtension.TraceAlgebra
public import HDHC.Statements.Cell.TraceExists
public import HDHC.Statements.Cell.TraceUnique
public import Homogenization.Sobolev.Foundations.PoincareMeanZero
public import Homogenization.Ambient.CoefficientField
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The bilinear form of the forward problem

Helper for `HDHC.ForwardExtension.Stmt`. On `H¹(O)` the trace is a bounded operator, and `b(u, w) =
∫_O ∇w · 𝐚 ∇u + Σ_x σ_x ∫_{patch x} g_u g_w` is bounded and coercive. The weak equation is `b(u, w)
= ℓ(w)` for all `w`, so Lax-Milgram solves it.
-/

public section

open MeasureTheory

namespace HDHC.C3

variable {d : ℕ}

/-! ## The trace operator -/

/-- The trace as a bounded operator `H¹(O) → L²(∂O)`, with what is used of it. -/
structure TraceData (O : Box d) where
  T : H1Space O.toSet →L[ℝ] Lp ℝ 2 O.surface
  isTrace : ∀ z : H1Space O.toSet, IsTrace O (val z) (T z)
  ae_eq : ∀ (u : H1Function O.toSet) (g : Vec d → ℝ), IsTrace O u g → g =ᵐ[O.surface] T (toSpace u)

theorem norm_sq_surface {O : Box d} (f : Lp ℝ 2 O.surface) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂O.surface := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

theorem nonempty_traceData (O : Box d) (hO : O.IsNondegenerate) (hE : TraceExists.Stmt)
    (hU : TraceUnique.Stmt) : Nonempty (TraceData O) := by
  obtain ⟨hex, c, hc⟩ := hE d O hO
  choose g hg using hex
  have huniq := (hU d O hO).1
  let t : H1Space O.toSet → Lp ℝ 2 O.surface := fun z => (hg (val z)).memL2.toLp (g (val z))
  have ht : ∀ z, IsTrace O (val z) (t z) := fun z =>
    isTrace_congr (hg (val z)) (ae_eq_refl _) (ae_eq_refl _) (MemLp.coeFn_toLp _).symm
  have hae : ∀ (u : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O u h →
      h =ᵐ[O.surface] t (toSpace u) := fun u h hu =>
    huniq u (val (toSpace u)) h _ hu (ht (toSpace u)) (val_toSpace_toFun u).symm
  have hadd : ∀ z w, t (z + w) = t z + t w := by
    intro z w
    have h1 := hae _ _ (isTrace_add hO (ht z) (ht w))
    have h2 : toSpace (add (val z) (val w)) = z + w := by
      conv_rhs => rw [← toSpace_val (z + w)]
      exact toSpace_congr (val_add_toFun z w).symm (val_add_grad z w).symm
    rw [h2] at h1
    exact Lp.ext (h1.symm.trans (Lp.coeFn_add _ _).symm)
  have hsmul : ∀ (r : ℝ) z, t (r • z) = r • t z := by
    intro r z
    have h1 := hae _ _ (isTrace_smul r (ht z))
    have h2 : toSpace (smul r (val z)) = r • z := by
      conv_rhs => rw [← toSpace_val (r • z)]
      exact toSpace_congr (val_smul_toFun r z).symm (val_smul_grad r z).symm
    rw [h2] at h1
    refine Lp.ext (h1.symm.trans ?_)
    exact (Lp.coeFn_smul r (t z)).symm
  let L : H1Space O.toSet →ₗ[ℝ] Lp ℝ 2 O.surface :=
    { toFun := t, map_add' := hadd, map_smul' := hsmul }
  have hbound : ∀ z, ‖L z‖ ≤ √|c| * ‖z‖ := by
    intro z
    have h := hc (val z) _ (ht z) 1 one_pos le_rfl
    rw [inv_one, one_mul, one_mul, ← norm_sq_eq, ← norm_sq_surface] at h
    have h2 : ‖t z‖ ^ 2 ≤ (√|c| * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg c)]
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  exact ⟨⟨L.mkContinuous _ hbound, ht, hae⟩⟩

/-! ## The sum over the patches -/

variable {X : Type*} [Fintype X] {O : Box d} {𝒦 : ContactSystem d X}

theorem sum_setIntegral_patch (h𝒦 : 𝒦.IsValid O) {f : Vec d → ℝ} (hf : Integrable f O.surface) :
    ∑ x, ∫ y in 𝒦.patch x, f y ∂O.surface = ∫ y, f y ∂O.surface := by
  rw [← integral_iUnion_fintype h𝒦.measurable h𝒦.disjoint fun x => hf.integrableOn]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have h : ∀ᵐ y ∂O.surface, y ∈ ⋃ x, 𝒦.patch x := mem_ae_iff.2 h𝒦.cover
  exact h.mono fun y hy h => absurd hy h

/-! ## Coercivity of the energy and the trace -/

private theorem isOpenBoundedConvexDomain_box (O : Box d) :
    Homogenization.IsOpenBoundedConvexDomain O.toSet := by
  refine ⟨O.isOpen_toSet, ?_, ?_⟩
  · obtain ⟨R, hR0, hR⟩ := O.isCompact_closedSet.isBounded.exists_pos_norm_le
    refine ⟨R, hR0, fun x hx i => ?_⟩
    have h := (norm_le_pi_norm x i).trans (hR x (O.toSet_subset_closedSet hx))
    rwa [Real.norm_eq_abs] at h
  · rw [O.toSet_eq_pi]
    exact convex_pi fun i _ => convex_Ioo _ _

/-- Poincaré on a box, with some constant. -/
theorem exists_poincare (O : Box d) : ∃ C : ℝ, ∀ u : H1Function O.toSet,
    ∃ m : ℝ, (∫ x in O.toSet, (u.toFun x - m) ^ 2) ≤
      C * ∫ x in O.toSet, vecNormSq (u.grad x) := by
  have : IsFiniteMeasure (Homogenization.volumeMeasureOn O.toSet) :=
    ⟨by
      change (volume.restrict O.toSet) Set.univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.2 O.volume_ne_top⟩
  obtain ⟨C, hC, h⟩ := Homogenization.exists_poincare_constant_of_isOpenBoundedConvexDomain
    (isOpenBoundedConvexDomain_box O)
  refine ⟨C ^ 2, fun u => ⟨Homogenization.integralAverage O.toSet u.toLib.toFun, ?_⟩⟩
  set w := u.toLib.toMeanZero
  have h1 := h w
  have h2 : w.valueL2Norm ^ 2 = ∫ x in O.toSet,
      (u.toFun x - Homogenization.integralAverage O.toSet u.toLib.toFun) ^ 2 := by
    change ‖w.toH1Function.toScalarL2‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [w.toH1Function.coeFn_toScalarL2] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    congr 1
  have h3 : w.gradientL2Norm ^ 2 ≤ ∫ x in O.toSet, vecNormSq (u.grad x) := by
    change ‖w.toH1Function.gradToVectorL2‖ ^ 2 ≤ _
    set F := w.toH1Function.gradToVectorL2
    have hFae : F =ᵐ[volume.restrict O.toSet] u.grad := by
      filter_upwards [w.toH1Function.coeFn_gradToVectorL2] with x hx
      rw [hx]
      exact u.toLib.grad_subAverage x
    have hnorm : ∀ ξ : Vec d, ‖ξ‖ ^ 2 ≤ vecNormSq ξ := by
      intro ξ
      have h0 : 0 ≤ vecNormSq ξ := vecNormSq_nonneg ξ
      have h1 : ‖ξ‖ ≤ √(vecNormSq ξ) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        rw [sq]
        exact Finset.single_le_sum (f := fun j => ξ j * ξ j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h2 := pow_le_pow_left₀ (norm_nonneg ξ) h1 2
      rwa [Real.sq_sqrt h0] at h2
    have hsq : ‖F‖ ^ 2 = (∫ x in O.toSet, ‖u.grad x‖ ^ 2) := by
      have h := Lp.norm_def F
      rw [h, eLpNorm_congr_ae hFae,
        MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
          (H1Function.memLp_grad u),
        ENNReal.toReal_ofReal (by positivity)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
      norm_num
    rw [hsq]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      (integrable_vecNormSq u.gradMemL2) (ae_of_all _ fun x => hnorm _)
  calc (∫ x in O.toSet, (u.toFun x - Homogenization.integralAverage O.toSet u.toLib.toFun) ^ 2)
      = w.valueL2Norm ^ 2 := h2.symm
    _ ≤ (C * w.gradientL2Norm) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = C ^ 2 * w.gradientL2Norm ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * ∫ x in O.toSet, vecNormSq (u.grad x) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

private theorem surface_real_pos [NeZero d] (O : Box d) (hO : O.IsNondegenerate) :
    0 < O.surface.real Set.univ := by
  let i : Fin d := 0
  have h1 : 0 < O.faceMeasure i (O.hi i) Set.univ := by
    rw [O.faceMeasure_univ, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ => (ENNReal.ofReal_pos.2 (sub_pos.2 (hO j))).ne'
  have h2 : O.faceMeasure i (O.hi i) ≤ O.surface :=
    (Measure.le_add_right le_rfl).trans (Finset.single_le_sum
      (f := fun i => O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i))
      (fun _ _ => Measure.zero_le _) (Finset.mem_univ i))
  exact ENNReal.toReal_pos (h1.trans_le (h2 _)).ne' (measure_ne_top _ _)

/-- `‖u‖²_{H¹} ≤ C (‖∇u‖² + ‖g_u‖²_{∂O})`. -/
theorem TraceData.exists_coercive [NeZero d] (D : TraceData O) (hO : O.IsNondegenerate) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : H1Space O.toSet,
      ‖z‖ ^ 2 ≤ C * ((∫ x in O.toSet, vecNormSq ((val z).grad x)) + ‖D.T z‖ ^ 2) := by
  obtain ⟨CP, hP⟩ := exists_poincare O
  set k := toSpace (const O 1) with hk
  have hTk : D.T k =ᵐ[O.surface] fun _ => (1 : ℝ) := (D.ae_eq _ _ (isTrace_const O hO 1)).symm
  have hTk0 : 0 < ‖D.T k‖ := by
    have h : ‖D.T k‖ ^ 2 = O.surface.real Set.univ := by
      rw [norm_sq_surface, integral_congr_ae (g := fun _ => (1 : ℝ))
        (hTk.mono fun x hx => by simp [hx])]
      simp
    have h2 := surface_real_pos O hO
    rw [← h] at h2
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by simp [← h0] at h2
  set K := √(|CP| + 1) with hK
  set A := K + ‖D.T‖ * K * ‖k‖ / ‖D.T k‖ with hA
  set B := ‖k‖ / ‖D.T k‖ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 * (A ^ 2 + B ^ 2) + 1, by positivity, fun z => ?_⟩
  set G := ∫ x in O.toSet, vecNormSq ((val z).grad x) with hG
  have hG0 : 0 ≤ G := integral_nonneg fun x => vecNormSq_nonneg _
  obtain ⟨m, hm⟩ := hP (val z)
  set w := z - m • k with hw
  have hzw : z = w + m • k := by rw [hw, sub_add_cancel]
  -- the fluctuation
  have hkf : (val (m • k)).toFun =ᵐ[volume.restrict O.toSet] fun _ => m := by
    filter_upwards [val_smul_toFun m k, val_toSpace_toFun (const O 1)] with x h1 h2
    rw [h1, hk, h2]
    simp [const]
  have hkg : (val (m • k)).grad =ᵐ[volume.restrict O.toSet] fun _ => 0 := by
    filter_upwards [val_smul_grad m k, val_toSpace_grad (const O 1)] with x h1 h2
    rw [h1, hk, h2]
    simp [const]
  have hzf : (val z).toFun =ᵐ[volume.restrict O.toSet]
      fun x => (val w).toFun x + m := by
    have h := val_add_toFun w (m • k)
    rw [← hzw] at h
    filter_upwards [h, hkf] with x h1 h2
    rw [h1, h2]
  have hzg : (val z).grad =ᵐ[volume.restrict O.toSet] (val w).grad := by
    have h := val_add_grad w (m • k)
    rw [← hzw] at h
    filter_upwards [h, hkg] with x h1 h2
    rw [h1, h2, add_zero]
  have hwn : ‖w‖ ≤ K * √G := by
    have h : ‖w‖ ^ 2 ≤ (|CP| + 1) * G := by
      have h1 : (∫ x in O.toSet, (val w).toFun x ^ 2) =
          ∫ x in O.toSet, ((val z).toFun x - m) ^ 2 :=
        integral_congr_ae (hzf.mono fun x hx => by simp [hx])
      have h2 : (∫ x in O.toSet, vecNormSq ((val w).grad x)) = G :=
        integral_congr_ae (hzg.mono fun x hx => by simp [hx])
      rw [norm_sq_eq, h1, h2, add_mul, one_mul]
      exact add_le_add (hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hG0)) le_rfl
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rwa [mul_pow, hK, Real.sq_sqrt (by positivity), Real.sq_sqrt hG0]
  have hconst : |m| * ‖D.T k‖ ≤ ‖D.T z‖ + ‖D.T‖ * (K * √G) := by
    have h1 : D.T (m • k) = D.T z - D.T w := by
      rw [eq_sub_iff_add_eq, add_comm, ← map_add, ← hzw]
    have h2 : ‖D.T (m • k)‖ = |m| * ‖D.T k‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
    rw [← h2, h1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (D.T.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left hwn (ContinuousLinearMap.opNorm_nonneg D.T))
  have hz : ‖z‖ ≤ A * √G + B * ‖D.T z‖ := by
    have h1 : ‖z‖ ≤ ‖w‖ + |m| * ‖k‖ := by
      conv_lhs => rw [hzw]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : |m| * ‖k‖ ≤ (‖D.T z‖ + ‖D.T‖ * (K * √G)) * B := by
      have h3 : |m| * ‖k‖ = (|m| * ‖D.T k‖) * B := by
        rw [hB]; field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_right hconst hB0
    have h4 : A * √G + B * ‖D.T z‖ =
        K * √G + (‖D.T z‖ + ‖D.T‖ * (K * √G)) * B := by
      rw [hA, hB]; ring
    rw [h4]
    exact h1.trans (add_le_add hwn h2)
  have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h5 : √G ^ 2 = G := Real.sq_sqrt hG0
  have h6 : (A * √G + B * ‖D.T z‖) ^ 2 ≤ 2 * (A ^ 2 * G + B ^ 2 * ‖D.T z‖ ^ 2) := by
    have := add_sq_le (a := A * √G) (b := B * ‖D.T z‖)
    rwa [mul_pow, mul_pow, h5] at this
  refine h.trans (h6.trans ?_)
  nlinarith only [sq_nonneg A, sq_nonneg B, hG0, sq_nonneg ‖D.T z‖,
    mul_nonneg (sq_nonneg A) (sq_nonneg ‖D.T z‖), mul_nonneg (sq_nonneg B) hG0]

/-! ## The bilinear form -/

/-- `∫_O ∇w · 𝐚 ∇z`. -/
@[expose] noncomputable def flux (a : CoeffField d) (z w : H1Space O.toSet) : ℝ :=
  ∫ x in O.toSet, vecDot ((val w).grad x) (matVecMul (a x) ((val z).grad x))

variable {a : CoeffField d}

theorem abs_flux_le (ha : IsEllipticOn O.toSet a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : H1Space O.toSet, |flux a z w| ≤ C * ‖z‖ * ‖w‖ := by
  obtain ⟨-, lam, Lam, hell⟩ := ha
  refine ⟨|Lam|, abs_nonneg _, fun z w => ?_⟩
  have hsnd : ∀ v : H1Space O.toSet, ‖v.1.snd‖ ≤ ‖v‖ := fun v => by
    have h := WithLp.prod_norm_sq_eq_of_L2 v.1
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change _ ≤ ‖v.1‖ ^ 2
    rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hof : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hz : MemLp (z.1.snd : Vec d → Homogenization.HilbertVec d) (ENNReal.ofReal 2)
      (volume.restrict O.toSet) := by rw [hof]; exact Lp.memLp z.1.snd
  have hw : MemLp (w.1.snd : Vec d → Homogenization.HilbertVec d) (ENNReal.ofReal 2)
      (volume.restrict O.toSet) := by rw [hof]; exact Lp.memLp w.1.snd
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict O.toSet)
    Real.HolderConjugate.two_two hw hz
  have hnorm : ∀ v : H1Space O.toSet,
      (∫ x in O.toSet, ‖v.1.snd x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖v.1.snd‖ := fun v => by
    have h : ‖v.1.snd‖ ^ 2 = ∫ x in O.toSet, ‖v.1.snd x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
    simp only [Real.rpow_two]
    rw [← h, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, hnorm] at hCS
  have hpt : ∀ᵐ x ∂volume.restrict O.toSet,
      ‖vecDot ((val w).grad x) (matVecMul (a x) ((val z).grad x))‖ ≤
        |Lam| * (‖w.1.snd x‖ * ‖z.1.snd x‖) := by
    filter_upwards [hell, val_grad_ae z, val_grad_ae w] with x hx h1 h2
    have hN : ∀ v : Homogenization.HilbertVec d, ‖v‖ ^ 2 = vecNormSq v.toVec := fun v => by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, vecNormSq, vecDot, ← sq]
    have h3 : vecNormSq (matVecMul (a x) ((val z).grad x)) ≤
        Lam ^ 2 * vecNormSq ((val z).grad x) :=
      Homogenization.vecNormSq_matVecMul_le_of_isEllipticMatrix (lam := lam) hx _
    have h4 := (vecDot_sq_le ((val w).grad x) (matVecMul (a x) ((val z).grad x))).trans
      (mul_le_mul_of_nonneg_left h3 (vecNormSq_nonneg _))
    rw [h1, h2, ← hN, ← hN] at h4
    rw [h1, h2, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq (h4.trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, sq_abs]
    ring
  have hint : Integrable (fun x => ‖w.1.snd x‖ * ‖z.1.snd x‖) (volume.restrict O.toSet) :=
    (Lp.memLp w.1.snd).norm.integrable_mul (Lp.memLp z.1.snd).norm
  have h := norm_integral_le_of_norm_le (hint.const_mul |Lam|) hpt
  rw [integral_const_mul, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hCS.trans ?_) (abs_nonneg _)
  rw [mul_comm]
  exact mul_le_mul (hsnd z) (hsnd w) (norm_nonneg _) (norm_nonneg _)

theorem flux_add_left (ha : IsEllipticOn O.toSet a) (z z' w : H1Space O.toSet) :
    flux a (z + z') w = flux a z w + flux a z' w := by
  unfold flux
  rw [← integral_add (integrable_flux ha (val w).gradMemL2 (val z).gradMemL2)
    (integrable_flux ha (val w).gradMemL2 (val z').gradMemL2)]
  refine integral_congr_ae ((val_add_grad z z').mono fun x hx => ?_)
  simp only [hx, vecDot, matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem flux_add_right (ha : IsEllipticOn O.toSet a) (z w w' : H1Space O.toSet) :
    flux a z (w + w') = flux a z w + flux a z w' := by
  unfold flux
  rw [← integral_add (integrable_flux ha (val w).gradMemL2 (val z).gradMemL2)
    (integrable_flux ha (val w').gradMemL2 (val z).gradMemL2)]
  refine integral_congr_ae ((val_add_grad w w').mono fun x hx => ?_)
  simp only [hx, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem flux_smul_left (c : ℝ) (z w : H1Space O.toSet) :
    flux a (c • z) w = c * flux a z w := by
  unfold flux
  rw [← integral_const_mul]
  refine integral_congr_ae ((val_smul_grad c z).mono fun x hx => ?_)
  simp only [hx, vecDot, matVecMul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]

theorem flux_smul_right (c : ℝ) (z w : H1Space O.toSet) :
    flux a z (c • w) = c * flux a z w := by
  unfold flux
  rw [← integral_const_mul]
  refine integral_congr_ae ((val_smul_grad c w).mono fun x hx => ?_)
  simp only [hx, vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- The boundary term `Σ_x σ_x ∫_{patch x} g h` as a bounded bilinear form on `L²(∂O)`. -/
noncomputable def boundaryForm (O : Box d) (𝒦 : ContactSystem d X) :
    Lp ℝ 2 O.surface →L[ℝ] Lp ℝ 2 O.surface →L[ℝ] ℝ :=
  ∑ x, 𝒦.cond x • (innerSL ℝ).bilinearComp
    (LpToLpRestrictCLM (Vec d) ℝ ℝ O.surface 2 (𝒦.patch x))
    (LpToLpRestrictCLM (Vec d) ℝ ℝ O.surface 2 (𝒦.patch x))

theorem boundaryForm_apply (g h : Lp ℝ 2 O.surface) :
    boundaryForm O 𝒦 g h = ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, g y * h y ∂O.surface := by
  simp only [boundaryForm, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (𝒦.patch x) g,
    LpToLpRestrictCLM_coeFn ℝ (𝒦.patch x) h] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The load functional of the voltage `f`. -/
noncomputable def load (O : Box d) (𝒦 : ContactSystem d X) (f : X → ℝ) :
    Lp ℝ 2 O.surface →L[ℝ] ℝ :=
  ∑ x, (𝒦.cond x * f x) • (innerSL ℝ (indicatorConstLp 2 (μ := O.surface.restrict (𝒦.patch x))
      MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ))).comp
    (LpToLpRestrictCLM (Vec d) ℝ ℝ O.surface 2 (𝒦.patch x))

theorem load_apply (f : X → ℝ) (h : Lp ℝ 2 O.surface) :
    load O 𝒦 f h = ∑ x, 𝒦.cond x * f x * ∫ y in 𝒦.patch x, h y ∂O.surface := by
  simp only [load, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [innerSL_apply_apply, L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ (𝒦.patch x) h)

/-- The bilinear form `b(z, w) = ∫_O ∇w · 𝐚 ∇z + Σ_x σ_x ∫_{patch x} g_z g_w`. -/
noncomputable def form (D : TraceData O) (𝒦 : ContactSystem d X) (a : CoeffField d)
    (ha : IsEllipticOn O.toSet a) : H1Space O.toSet →L[ℝ] H1Space O.toSet →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (flux (O := O) a) (flux_add_left ha) flux_smul_left (flux_add_right ha)
      flux_smul_right).mkContinuous₂ (Classical.choose (abs_flux_le ha))
    (fun z w => (Classical.choose_spec (abs_flux_le ha)).2 z w) +
  (boundaryForm O 𝒦).bilinearComp D.T D.T

theorem form_apply (D : TraceData O) (ha : IsEllipticOn O.toSet a) (z w : H1Space O.toSet) :
    form D 𝒦 a ha z w = flux a z w +
      ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, D.T z y * D.T w y ∂O.surface := by
  rw [← boundaryForm_apply]
  rfl

theorem isCoercive_form [NeZero d] (D : TraceData O) (hO : O.IsNondegenerate)
    (h𝒦 : 𝒦.IsValid O) (ha : IsEllipticOn O.toSet a) : IsCoercive (form D 𝒦 a ha) := by
  obtain ⟨C, hC, hcoer⟩ := D.exists_coercive hO
  obtain ⟨hm, lam, Lam, hell⟩ := id ha
  have hne : NeZero (volume.restrict O.toSet) := by
    refine ⟨fun h => ?_⟩
    have h1 : volume O.toSet = 0 := by rw [← Measure.restrict_apply_self, h]; rfl
    have h2 : O.toSet.Nonempty :=
      ⟨fun i => (O.lo i + O.hi i) / 2, fun i => ⟨by linarith [hO i], by linarith [hO i]⟩⟩
    exact (O.isOpen_toSet.measure_pos volume h2).ne' h1
  have hlam : 0 < lam := by
    obtain ⟨x, hx⟩ := hell.exists
    exact hx.1
  set c := (1 + lam⁻¹ + ∑ x, (𝒦.cond x)⁻¹)⁻¹ with hc
  have hs : ∀ x, 0 ≤ (𝒦.cond x)⁻¹ := fun x => inv_nonneg.2 (h𝒦.cond_pos x).le
  have hc0 : 0 < c := by
    have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hs x
    positivity
  have hle : ∀ r : ℝ, 0 < r → r⁻¹ ≤ 1 + lam⁻¹ + ∑ x, (𝒦.cond x)⁻¹ → c ≤ r := fun r hr h => by
    rw [hc]
    exact inv_le_of_inv_le₀ hr h
  have hclam : c ≤ lam := hle lam hlam (by
    have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hs x
    linarith)
  have hccond : ∀ x, c ≤ 𝒦.cond x := fun x => hle _ (h𝒦.cond_pos x) (by
    have h1 := Finset.single_le_sum (fun y _ => hs y) (Finset.mem_univ x)
    have h2 := inv_pos.2 hlam
    linarith)
  refine ⟨c / C, div_pos hc0 hC, fun z => ?_⟩
  set G := ∫ x in O.toSet, vecNormSq ((val z).grad x) with hG
  have h1 : c * G ≤ flux a z z := by
    rw [hG, ← integral_const_mul]
    refine integral_mono_ae ((integrable_vecNormSq (val z).gradMemL2).const_mul c)
      (integrable_flux ha (val z).gradMemL2 (val z).gradMemL2) ?_
    filter_upwards [hell] with x hx
    exact (mul_le_mul_of_nonneg_right hclam (vecNormSq_nonneg _)).trans (hx.2.2.1 _)
  have h2 : c * ‖D.T z‖ ^ 2 ≤
      ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, D.T z y * D.T z y ∂O.surface := by
    have hint : Integrable (fun y => D.T z y * D.T z y) O.surface :=
      (Lp.memLp (D.T z)).integrable_mul (Lp.memLp (D.T z))
    rw [norm_sq_surface]
    simp only [sq]
    rw [← sum_setIntegral_patch h𝒦 hint, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hccond x)
      (integral_nonneg fun y => mul_self_nonneg _)
  rw [form_apply, mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ hC]
  refine (mul_le_mul_of_nonneg_left (hcoer z) hc0.le).trans ?_
  rw [← hG, mul_left_comm, mul_add, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le

/-! ## The weak equation -/

theorem isForwardExtension_iff (D : TraceData O) (ha : IsEllipticOn O.toSet a) (f : X → ℝ)
    (u : H1Function O.toSet) (g : Vec d → ℝ) :
    IsForwardExtension O 𝒦 a f u g ↔
      IsTrace O u g ∧ ∀ w, form D 𝒦 a ha (toSpace u) w = load O 𝒦 f (D.T w) := by
  have key : IsTrace O u g → ∀ (v : H1Function O.toSet) (h : Vec d → ℝ), IsTrace O v h →
      (∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (u.grad x)) =
          ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, h y * (f x - g y) ∂O.surface ↔
        form D 𝒦 a ha (toSpace u) (toSpace v) = load O 𝒦 f (D.T (toSpace v))) := by
    intro hu v h hv
    have h1 : flux a (toSpace u) (toSpace v) =
        ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (u.grad x)) := by
      refine integral_congr_ae ?_
      filter_upwards [val_toSpace_grad u, val_toSpace_grad v] with x hx hx'
      rw [hx, hx']
    have hg := D.ae_eq u g hu
    have hh := D.ae_eq v h hv
    have h2 : ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, h y * (f x - g y) ∂O.surface =
        load O 𝒦 f (D.T (toSpace v)) -
          ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, D.T (toSpace u) y * D.T (toSpace v) y ∂O.surface := by
      rw [load_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have i1 : Integrable (fun y => D.T (toSpace v) y) (O.surface.restrict (𝒦.patch x)) :=
        ((Lp.memLp (D.T (toSpace v))).restrict _).integrable one_le_two
      have i2 : Integrable (fun y => D.T (toSpace u) y * D.T (toSpace v) y)
          (O.surface.restrict (𝒦.patch x)) :=
        ((Lp.memLp (D.T (toSpace u))).restrict _).integrable_mul
          ((Lp.memLp (D.T (toSpace v))).restrict _)
      rw [mul_assoc, ← mul_sub, ← integral_const_mul (f x), ← integral_sub (i1.const_mul _) i2]
      congr 1
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hg, hh] with y hy hy'
      rw [hy, hy']
      ring
    rw [form_apply, h1, h2, eq_sub_iff_add_eq]
  constructor
  · rintro ⟨hu, hw⟩
    refine ⟨hu, fun w => ?_⟩
    have h := (key hu (val w) (D.T w) (D.isTrace w)).1 (hw _ _ (D.isTrace w))
    rwa [toSpace_val] at h
  · rintro ⟨hu, hw⟩
    exact ⟨hu, fun v h hv => (key hu v h hv).2 (hw _)⟩

/-- A coercive form on a Hilbert space represents every functional. -/
theorem existsUnique_of_isCoercive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B) (ℓ : H →L[ℝ] ℝ) :
    ∃! u : H, ∀ w, B u w = ℓ w := by
  obtain ⟨c, hc, h⟩ := hB
  have hB' : IsCoercive B := ⟨c, hc, h⟩
  have hsol : ∃ u : H, ∀ w, B u w = ℓ w := by
    refine ⟨hB'.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm ℓ),
      fun w => ?_⟩
    rw [← hB'.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
  obtain ⟨u, hu⟩ := hsol
  refine ⟨u, hu, fun v hv => ?_⟩
  have h0 : B (v - u) (v - u) = 0 := by
    have h : ∀ w, B (v - u) w = 0 := fun w => by
      rw [map_sub, sub_apply, hv, hu, sub_self]
    exact h _
  have h1 := h (v - u)
  rw [h0, mul_assoc] at h1
  have h2 : ‖v - u‖ * ‖v - u‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (mul_self_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (mul_self_eq_zero.1 h2))

end HDHC.C3
