module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Proofs.Cell.TraceZero
public import HDHC.Proofs.Cell.TraceUnique
public import HDHC.Proofs.Cell.ForwardExtension.Form
public import HDHC.Proofs.CellFour.ContactRefinement.Average

/-!
# The forward extensions of the averages converge

With `w = u_e - u`, the weak equations give
`∫ ∇w · 𝐚 ∇w + e⁻¹ ∫ g_w² = e⁻¹ ∫ g_w (z_e - g) - ∫ ∇w · 𝐚 ∇u`.
The last functional of `w` vanishes when the trace of `w` does, so it is at most
`η ‖w‖ + M_η ‖g_w‖`. Hence `w → 0` in `H¹` and `e⁻¹ ∫ g_w² → 0`.
-/

public section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ENNReal

namespace HDHC.CellB.ContactRefinement

variable {d k : ℕ}

/-- A functional that vanishes on the kernel of `T` is small against `‖z‖`, up to a multiple of
`‖T z‖`. -/
theorem abs_le_of_ker_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (ℓ : E →L[ℝ] ℝ) (h : ∀ z, T z = 0 → ℓ z = 0) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |ℓ z| ≤ η * ‖z‖ + M * ‖T z‖ := by
  set r := (InnerProductSpace.toDual ℝ E).symm ℓ with hr
  have hrz : ∀ z, inner ℝ r z = ℓ z := fun z => InnerProductSpace.toDual_symm_apply
  have hker : (LinearMap.range (adjoint T : F →ₗ[ℝ] E))ᗮ = LinearMap.ker (T : E →ₗ[ℝ] F) := by
    rw [orthogonal_range, adjoint_adjoint]
  have hmem : r ∈ (LinearMap.range (adjoint T : F →ₗ[ℝ] E)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hker, Submodule.mem_orthogonal']
    exact fun z hz => (hrz z).trans (h z hz)
  have hcl : r ∈ closure (LinearMap.range (adjoint T : F →ₗ[ℝ] E) : Set E) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hmem
  obtain ⟨s, ⟨q, rfl⟩, hs⟩ := Metric.mem_closure_iff.1 hcl η hη
  refine ⟨‖q‖, norm_nonneg _, fun z => ?_⟩
  have e : ℓ z = inner ℝ (r - adjoint T q) z + inner ℝ q (T z) := by
    rw [← adjoint_inner_left, ← inner_add_left, sub_add_cancel, hrz]
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm _ _))
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← dist_eq_norm]
  exact hs.le

/-- From `κ S ≤ A + (η c + M √e) √S` with `A, e → 0` for every `η > 0`, `S → 0`. -/
theorem tendsto_of_quadratic {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) {S A e : ℕ → ℝ}
    (hS : ∀ n, 0 ≤ S n) (hA : Tendsto A atTop (𝓝 0))
    (he0 : Tendsto e atTop (𝓝 0))
    (h : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ n, κ * S n ≤ A n + (η * c + M * √(e n)) * √(S n)) :
    Tendsto S atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hS n),
    fun ε hε => ?_⟩
  set η := √(ε * κ ^ 2 / 2) / (c + 1) with hη
  have hη0 : 0 < η := div_pos (Real.sqrt_pos.2 (by positivity)) (by linarith)
  obtain ⟨M, hM⟩ := h η hη0
  set b : ℕ → ℝ := fun n => η * c + M * √(e n) with hb
  have hbt : Tendsto b atTop (𝓝 (η * c)) := by
    have h1 := ((he0.sqrt).const_mul M).const_add (η * c)
    rwa [Real.sqrt_zero, mul_zero, add_zero] at h1
  have hlim : Tendsto (fun n => 2 * A n / κ + b n ^ 2 / κ ^ 2) atTop
      (𝓝 (2 * 0 / κ + (η * c) ^ 2 / κ ^ 2)) :=
    ((hA.const_mul 2).div_const κ).add ((hbt.pow 2).div_const _)
  have hlt : 2 * 0 / κ + (η * c) ^ 2 / κ ^ 2 < ε := by
    rw [mul_zero, zero_div, zero_add, div_lt_iff₀ (by positivity)]
    have h1 : η * c ≤ √(ε * κ ^ 2 / 2) := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have h2 := pow_le_pow_left₀ (mul_nonneg hη0.le hc) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    have : 0 < ε * κ ^ 2 := by positivity
    linarith
  refine (hlim.eventually_lt_const hlt).mono fun n hn => lt_of_le_of_lt ?_ hn
  have h1 := hM n
  have h2 : √(S n) ^ 2 = S n := Real.sq_sqrt (hS n)
  change κ * S n ≤ A n + b n * √(S n) at h1
  rw [div_add_div _ _ hκ.ne' (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (κ * √(S n) - b n), mul_le_mul_of_nonneg_left h1 hκ.le,
    mul_nonneg hκ.le (mul_nonneg hκ.le hκ.le)]

/-- A sequence with `∫ f_n² → 0` tends to zero in `L²`. -/
theorem tendsto_eLpNorm_of_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have e : ∀ n, eLpNorm (f n) 2 μ = ENNReal.ofReal (‖(hf n).toLp (f n)‖) := fun n => by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hf n).eLpNorm_ne_top]
  have h1 : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h2 : ∀ n, ‖(hf n).toLp (f n)‖ = √(∫ x, f n x ^ 2 ∂μ) := fun n => by
      have h3 : ‖(hf n).toLp (f n)‖ ^ 2 = ∫ x, f n x ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ((hf n).coeFn_toLp.mono fun x hx => ?_)
        simp only [RCLike.inner_apply, conj_trivial, hx, sq]
      rw [← h3, Real.sqrt_sq (norm_nonneg _)]
    have h4 := h.sqrt
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun n => (h2 n).symm
  have h5 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h5
  exact h5.congr fun n => (e n).symm

theorem sum_square {f : Vec d → ℝ} (hf : Integrable f (cell d).toBox.surface) :
    ∑ x : Terminal d k, ∫ y in (cell d).square x, f y ∂(cell d).toBox.surface =
      ∫ y, f y ∂(cell d).toBox.surface :=
  C3.sum_setIntegral_patch (𝒦 := (cell d).contacts k (mesh k)⁻¹)
    (C6.cell_valid CellContacts.proof 0 k) hf

theorem congr_trace {O : Box d} {u : H1Function O.toSet} {g g' : Vec d → ℝ}
    (h : IsTrace O u g) (hg : g =ᵐ[O.surface] g') : IsTrace O u g' :=
  ⟨h.memL2.ae_eq hg, fun Φ hΦ =>
    (h.green Φ hΦ).trans (integral_congr_ae (hg.mono fun x hx => by simp only [hx]))⟩

/-- The weak equation of one forward extension, tested with `u_e - u`. -/
theorem energy_identity_le {a : CoeffField d} (ha : IsEllipticOn (cell d).toBox.toSet a)
    (D : C3.TraceData (cell d).toBox) {u ue : H1Function (cell d).toBox.toSet}
    {g ge : Vec d → ℝ} (hg : IsTrace (cell d).toBox u g) (z : Terminal d k → ℝ)
    (hF : IsForwardExtension (cell d).toBox ((cell d).contacts k (mesh k)⁻¹) a z ue ge) :
    let w := C3.toSpace ue - C3.toSpace u
    (D.T w =ᵐ[(cell d).toBox.surface] fun y => ge y - g y) ∧
    C3.flux a w w +
        (3 / 4) * ((mesh k)⁻¹ * ∫ y, (ge y - g y) ^ 2 ∂(cell d).toBox.surface) ≤
      (∑ x : Terminal d k, (mesh k)⁻¹ *
          ∫ y in (cell d).square x, (g y - z x) ^ 2 ∂(cell d).toBox.surface) -
        C3.flux a (C3.toSpace u) w := by
  intro w
  have hT : D.T w =ᵐ[(cell d).toBox.surface] fun y => ge y - g y := by
    have h1 := D.ae_eq ue ge hF.trace
    have h2 := D.ae_eq u g hg
    simp only [w, map_sub]
    filter_upwards [h1, h2, Lp.coeFn_sub (D.T (C3.toSpace ue)) (D.T (C3.toSpace u))] with y a1 a2 a3
    rw [a3, Pi.sub_apply, a1, a2]
  refine ⟨hT, ?_⟩
  have hgw : MemLp (fun y => ge y - g y) 2 (cell d).toBox.surface := hF.trace.memL2.sub hg.memL2
  have hweak := hF.weak (C3.val w) _ ((congr_trace (D.isTrace w) hT))
  have h1 : C3.flux a (C3.toSpace ue) w =
      ∫ x in (cell d).toBox.toSet, vecDot ((C3.val w).grad x) (matVecMul (a x) (ue.grad x)) := by
    refine integral_congr_ae ((C3.val_toSpace_grad ue).mono fun x hx => ?_)
    simp only [hx]
  have h2 : C3.flux a (C3.toSpace ue) w = C3.flux a (C3.toSpace u) w + C3.flux a w w := by
    rw [← C3.flux_add_left ha, add_sub_cancel]
  rw [← h1, h2] at hweak
  have hsq : Integrable (fun y => (ge y - g y) ^ 2) (cell d).toBox.surface := hgw.integrable_sq
  have hm := C6.mesh_pos k
  have h3 : ∑ x : Terminal d k, (mesh k)⁻¹ *
        ∫ y in (cell d).square x, (ge y - g y) * (z x - ge y) ∂(cell d).toBox.surface ≤
      ∑ x : Terminal d k, ((mesh k)⁻¹ *
          (∫ y in (cell d).square x, (g y - z x) ^ 2 ∂(cell d).toBox.surface) -
        (3 / 4) * ((mesh k)⁻¹ *
          ∫ y in (cell d).square x, (ge y - g y) ^ 2 ∂(cell d).toBox.surface)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have i1 : Integrable (fun y => (g y - z x) ^ 2)
        ((cell d).toBox.surface.restrict ((cell d).square x)) :=
      ((hg.memL2.sub (memLp_const (z x))).integrable_sq).restrict
    have i2 := hsq.restrict (s := (cell d).square x)
    have i3 : Integrable (fun y => (ge y - g y) * (z x - ge y))
        ((cell d).toBox.surface.restrict ((cell d).square x)) :=
      (hgw.integrable_mul ((memLp_const (z x)).sub hF.trace.memL2)).restrict
    have h := integral_mono i3 (i1.sub (i2.const_mul (3 / 4))) fun y => by
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg ((ge y - g y) / 2 + (g y - z x))]
    rw [integral_sub' i1 (i2.const_mul _), integral_const_mul] at h
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hm.le)).trans_eq ?_
    ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum (s := Finset.univ)
    (f := fun x : Terminal d k => (mesh k)⁻¹ *
      ∫ y in (cell d).square x, (ge y - g y) ^ 2 ∂(cell d).toBox.surface), ← Finset.mul_sum
    (f := fun x : Terminal d k => ∫ y in (cell d).square x, (ge y - g y) ^ 2
        ∂(cell d).toBox.surface),
    sum_square hsq] at h3
  have h4 : ∑ x : Terminal d k, ((cell d).contacts k (mesh k)⁻¹).cond x *
        ∫ y in ((cell d).contacts k (mesh k)⁻¹).patch x, (ge y - g y) * (z x - ge y)
            ∂(cell d).toBox.surface =
      ∑ x : Terminal d k, (mesh k)⁻¹ *
        ∫ y in (cell d).square x, (ge y - g y) * (z x - ge y) ∂(cell d).toBox.surface := rfl
  rw [h4] at hweak
  linarith

/-- The extensions converge to `u` in `H¹`, and their traces to the averages. -/
theorem extension_tendsto [NeZero d] {a : CoeffField d}
    (ha : IsEllipticOn (cell d).toBox.toSet a) {u : H1Function (cell d).toBox.toSet}
    {g : Vec d → ℝ} (hu : IsWeakSolution a u) (hg : IsTrace (cell d).toBox u g)
    (z : ∀ k, Terminal d k → ℝ)
    (hz : ∀ k x, z k x = ((cell d).toBox.surface.real ((cell d).square x))⁻¹ *
      ∫ y in (cell d).square x, g y ∂(cell d).toBox.surface)
    (ue : ℕ → H1Function (cell d).toBox.toSet) (ge : ℕ → Vec d → ℝ)
    (hF : ∀ k, IsForwardExtension (cell d).toBox ((cell d).contacts k (mesh k)⁻¹) a (z k)
      (ue k) (ge k)) :
    TendstoH1 ue u ∧
      Tendsto (fun k => ∑ x : Terminal d k, (mesh k)⁻¹ *
        ∫ y in (cell d).square x, (z k x - ge k y) ^ 2 ∂(cell d).toBox.surface) atTop (𝓝 0) := by
  have hO : (cell d).toBox.IsNondegenerate := cell_nondegenerate
  obtain ⟨D⟩ := C3.nonempty_traceData (cell d).toBox hO TraceExists.proof TraceUnique.proof
  obtain ⟨C, hC, hcoer⟩ := D.exists_coercive hO
  obtain ⟨-, lam, Lam, hell⟩ := id ha
  have hlam : 0 < lam := by
    have : NeZero (volume.restrict (cell d).toBox.toSet) := by
      refine ⟨fun h => ?_⟩
      have h1 := congrArg (fun μ : Measure (Vec d) => μ Set.univ) h
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at h1
      refine ((cell d).toBox.isOpen_toSet.measure_pos volume ⟨(cell d).center, fun i => ?_⟩).ne' h1
      rw [cell_lo, cell_hi]
      simp [cell, unitCell, intVec]
    exact hell.exists.choose_spec.1
  set w : ℕ → C3.H1Space (cell d).toBox.toSet := fun k => C3.toSpace (ue k) - C3.toSpace u with hw
  set X : ℕ → ℝ := fun k => ∫ x in (cell d).toBox.toSet, vecNormSq ((C3.val (w k)).grad x) with hX
  set B : ℕ → ℝ := fun k => (mesh k)⁻¹ * ∫ y, (ge k y - g y) ^ 2 ∂(cell d).toBox.surface with hB
  set A : ℕ → ℝ := fun k => ∑ x : Terminal d k, (mesh k)⁻¹ *
    ∫ y in (cell d).square x, (g y - z k x) ^ 2 ∂(cell d).toBox.surface with hA
  have hAt : Tendsto A atTop (𝓝 0) := average_tendsto hg z hz
  have hX0 : ∀ k, 0 ≤ X k := fun k => integral_nonneg fun _ => vecNormSq_nonneg _
  have hB0 : ∀ k, 0 ≤ B k := fun k =>
    mul_nonneg (inv_nonneg.2 (C6.mesh_pos k).le) (integral_nonneg fun _ => sq_nonneg _)
  have hid := fun k => energy_identity_le ha D hg (z k) (hF k)
  have hTsq : ∀ k, ‖D.T (w k)‖ ^ 2 = mesh k * B k := fun k => by
    have hm := C6.mesh_pos k
    rw [C3.norm_sq_surface, hB]
    dsimp only
    rw [mul_inv_cancel_left₀ hm.ne']
    exact integral_congr_ae ((hid k).1.mono fun y hy => by simp only [hw, hy])
  have hwn : ∀ k, ‖w k‖ ^ 2 ≤ C * (X k + mesh k * B k) := fun k => hTsq k ▸ hcoer (w k)
  have hwS : ∀ k, ‖w k‖ ^ 2 ≤ C * (X k + B k) := fun k => by
    refine (hwn k).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact add_le_add le_rfl (mul_le_of_le_one_left (hB0 k) (C6.mesh_le_one k))
  obtain ⟨CF, hCF, hflux⟩ := C3.abs_flux_le ha
  set ℓ : C3.H1Space (cell d).toBox.toSet →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := C3.flux a (C3.toSpace u)
      map_add' := C3.flux_add_right ha _
      map_smul' := fun c w => C3.flux_smul_right c _ w }
    (CF * ‖C3.toSpace u‖) (fun w => hflux _ w) with hℓ
  have hℓker : ∀ v, D.T v = 0 → ℓ v = 0 := by
    intro v hv
    have h1 : IsTrace (cell d).toBox (C3.val v) fun _ => 0 := by
      refine congr_trace (D.isTrace v) ?_
      rw [hv]
      exact Lp.coeFn_zero _ _ _
    obtain ⟨φ, hφ⟩ := (TraceZero.proof d (cell d).toBox hO).2.1 _ h1
    have h2 := hu φ
    have h3 : φ.grad = (C3.val v).grad := congrArg H1Function.grad hφ
    rw [h3] at h2
    refine Eq.trans (integral_congr_ae ((C3.val_toSpace_grad u).mono fun x hx => ?_)) h2
    simp only [hx]
  set κ := min lam (3 / 4) with hκ
  have hκ0 : 0 < κ := lt_min hlam (by norm_num)
  have hS : Tendsto (fun k => X k + B k) atTop (𝓝 0) := by
    refine tendsto_of_quadratic hκ0 (Real.sqrt_nonneg C)
      (fun k => add_nonneg (hX0 k) (hB0 k)) hAt tendsto_mesh
      fun η hη => ?_
    obtain ⟨M, hM0, hM⟩ := abs_le_of_ker_le D.T ℓ hℓker hη
    refine ⟨M, fun k => ?_⟩
    have hcoe : lam * X k ≤ C3.flux a (w k) (w k) := by
      rw [hX]
      dsimp only
      rw [← integral_const_mul]
      refine integral_mono_ae ((integrableOn_vecNormSq_grad _).const_mul _)
        (C3.integrable_flux ha (C3.val (w k)).gradMemL2 (C3.val (w k)).gradMemL2) ?_
      exact hell.mono fun x hx => hx.2.2.1 _
    have h1 : ‖w k‖ ≤ √C * √(X k + B k) := by
      rw [← Real.sqrt_mul hC.le]
      exact Real.le_sqrt_of_sq_le (hwS k)
    have h2 : ‖D.T (w k)‖ ≤ √(mesh k) * √(X k + B k) := by
      rw [← Real.sqrt_mul (C6.mesh_pos k).le]
      refine Real.le_sqrt_of_sq_le ((hTsq k).le.trans ?_)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hX0 k)) (C6.mesh_pos k).le
    have h3 : -(C3.flux a (C3.toSpace u) (w k)) ≤ η * ‖w k‖ + M * ‖D.T (w k)‖ :=
      (neg_le_abs _).trans (hM (w k))
    have h4 : C3.flux a (w k) (w k) + (3 / 4) * B k ≤
        A k - C3.flux a (C3.toSpace u) (w k) := (hid k).2
    have h5 : κ * (X k + B k) ≤ lam * X k + (3 / 4) * B k := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hX0 k))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hB0 k))
    have h6 := mul_le_mul_of_nonneg_left h1 hη.le
    have h7 := mul_le_mul_of_nonneg_left h2 hM0
    linarith
  have hXt : Tendsto X atTop (𝓝 0) :=
    squeeze_zero hX0 (fun k => le_add_of_nonneg_right (hB0 k)) hS
  have hBt : Tendsto B atTop (𝓝 0) :=
    squeeze_zero hB0 (fun k => le_add_of_nonneg_left (hX0 k)) hS
  have hwt : Tendsto (fun k => ‖w k‖ ^ 2) atTop (𝓝 0) := by
    have h := hS.const_mul C
    rw [mul_zero] at h
    exact squeeze_zero (fun _ => sq_nonneg _) hwS h
  have hval : ∀ k, (C3.val (w k)).toFun =ᵐ[volume.restrict (cell d).toBox.toSet]
        (fun x => (ue k).toFun x - u.toFun x) ∧
      (C3.val (w k)).grad =ᵐ[volume.restrict (cell d).toBox.toSet]
          fun x => (ue k).grad x - u.grad x := by
    intro k
    have e : C3.toSpace u + w k = C3.toSpace (ue k) := add_sub_cancel _ _
    constructor
    · have h := C3.val_add_toFun (C3.toSpace u) (w k)
      rw [e] at h
      filter_upwards [h, C3.val_toSpace_toFun u, C3.val_toSpace_toFun (ue k)] with x h1 h2 h3
      rw [← h3, h1, h2, add_sub_cancel_left]
    · have h := C3.val_add_grad (C3.toSpace u) (w k)
      rw [e] at h
      filter_upwards [h, C3.val_toSpace_grad u, C3.val_toSpace_grad (ue k)] with x h1 h2 h3
      rw [← h3, h1, h2, add_sub_cancel_left]
  refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
  · refine tendsto_eLpNorm_of_integral_sq (fun k => (ue k).memL2.sub u.memL2) ?_
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hwt
    rw [C3.norm_sq_eq]
    refine le_add_of_le_of_nonneg (le_of_eq (integral_congr_ae
      ((hval k).1.mono fun x hx => ?_))) (hX0 k)
    simp only [hx]
  · refine tendsto_eLpNorm_of_integral_sq
      (fun k => ((ue k).gradMemL2 i).sub (u.gradMemL2 i)) ?_
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hXt
    have hi : Integrable (fun x => ((ue k).grad x i - u.grad x i) ^ 2)
        (volume.restrict (cell d).toBox.toSet) :=
      (((ue k).gradMemL2 i).sub (u.gradMemL2 i)).integrable_sq
    refine integral_mono_ae hi (integrableOn_vecNormSq_grad _) ((hval k).2.mono fun x hx => ?_)
    simp only [hx, vecNormSq, vecDot, Pi.sub_apply, sq]
    exact Finset.single_le_sum
      (f := fun j => ((ue k).grad x j - u.grad x j) * ((ue k).grad x j - u.grad x j))
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  · have h := (hAt.const_mul 2).add (hBt.const_mul 2)
    rw [mul_zero, add_zero] at h
    refine squeeze_zero (fun k => Finset.sum_nonneg fun x _ =>
      mul_nonneg (inv_nonneg.2 (C6.mesh_pos k).le) (integral_nonneg fun _ => sq_nonneg _))
      (fun k => ?_) h
    have hm := C6.mesh_pos k
    have hsq : Integrable (fun y => (ge k y - g y) ^ 2) (cell d).toBox.surface :=
      ((hF k).trace.memL2.sub hg.memL2).integrable_sq
    rw [hA, hB]
    dsimp only
    rw [← sum_square (k := k) hsq]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have i1 : Integrable (fun y => (g y - z k x) ^ 2)
        ((cell d).toBox.surface.restrict ((cell d).square x)) :=
      ((hg.memL2.sub (memLp_const (z k x))).integrable_sq).restrict
    have i2 := hsq.restrict (s := (cell d).square x)
    have i3 : Integrable (fun y => (z k x - ge k y) ^ 2)
        ((cell d).toBox.surface.restrict ((cell d).square x)) :=
      (((memLp_const (z k x)).sub (hF k).trace.memL2).integrable_sq).restrict
    have h1 := integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun y => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (ge k y - g y - (g y - z k x))]
    rw [integral_add' (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hm.le)).trans_eq ?_
    ring

end HDHC.CellB.ContactRefinement
