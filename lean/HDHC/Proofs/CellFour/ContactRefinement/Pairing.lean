module

public import HDHC.Proofs.Cell.RobinEnergy
public import HDHC.Proofs.Cell.ForwardExtension
public import HDHC.Proofs.Cell.TraceOperations
public import HDHC.Proofs.CellFour.Composition
public import HDHC.Proofs.CellFour.ContactRefinement.Limit

/-!
# The limit of the pairing `⟨W(·, z_e), Λ_e z_e⟩`

By the weak equation tested with `W_i(·, u_e)`, the pairing is
`Σ_i ∫ ∇[W_i(y, u_e)] · 𝐚 ∇u_{e,i}` plus a remainder on the boundary. The first term converges by
the composition lemma, the remainder vanishes by the linear growth of `W`.
-/

public section

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal

namespace HDHC.CellB.ContactRefinement

variable {d k m : ℕ}

/-! ## The energy form along sequences in `H¹` -/

theorem tendsto_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have e : ∀ n, ∫ x, f n x ^ 2 ∂μ = (eLpNorm (f n) 2 μ).toReal ^ 2 := fun n => by
    rw [← Lp.norm_toLp (f n) (hf n), ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((hf n).coeFn_toLp.mono fun x hx => ?_)
    simp only [RCLike.inner_apply, conj_trivial, hx, sq]
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h1
  exact h1.congr fun n => (e n).symm

theorem tendsto_toSpace {U : Set (Vec d)} {f : ℕ → H1Function U} {f' : H1Function U}
    (h : TendstoH1 f f') : Tendsto (fun n => C3.toSpace (f n)) atTop (𝓝 (C3.toSpace f')) := by
  set e : ℕ → C3.H1Space U := fun n => C3.toSpace (f n) - C3.toSpace f' with he
  have hval : ∀ n, (C3.val (e n)).toFun =ᵐ[volume.restrict U]
        (fun x => (f n).toFun x - f'.toFun x) ∧
      (C3.val (e n)).grad =ᵐ[volume.restrict U] fun x => (f n).grad x - f'.grad x := by
    intro n
    have e1 : C3.toSpace f' + e n = C3.toSpace (f n) := add_sub_cancel _ _
    constructor
    · have h1 := C3.val_add_toFun (C3.toSpace f') (e n)
      rw [e1] at h1
      filter_upwards [h1, C3.val_toSpace_toFun f', C3.val_toSpace_toFun (f n)] with x a1 a2 a3
      rw [← a3, a1, a2, add_sub_cancel_left]
    · have h1 := C3.val_add_grad (C3.toSpace f') (e n)
      rw [e1] at h1
      filter_upwards [h1, C3.val_toSpace_grad f', C3.val_toSpace_grad (f n)] with x a1 a2 a3
      rw [← a3, a1, a2, add_sub_cancel_left]
  have hfun := tendsto_integral_sq (fun n => (f n).memL2.sub f'.memL2) h.fun_tendsto
  have hgrad := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_integral_sq (fun n => ((f n).gradMemL2 i).sub (f'.gradMemL2 i)) (h.grad_tendsto i)
  rw [Finset.sum_const_zero] at hgrad
  have hsq : Tendsto (fun n => ‖e n‖ ^ 2) atTop (𝓝 0) := by
    have h1 := hfun.add hgrad
    rw [add_zero] at h1
    refine h1.congr fun n => ?_
    rw [C3.norm_sq_eq]
    congr 1
    · exact integral_congr_ae ((hval n).1.mono fun x hx => by simp only [hx, Pi.sub_apply])
    · have hi : ∀ i ∈ Finset.univ, Integrable
          (fun x => ((f n).grad x i - f'.grad x i) ^ 2) (volume.restrict U) := fun i _ =>
        (((f n).gradMemL2 i).sub (f'.gradMemL2 i)).integrable_sq
      simp only [Pi.sub_apply]
      rw [← integral_finsetSum _ hi]
      refine integral_congr_ae ((hval n).2.mono fun x hx => ?_)
      simp only [hx, vecNormSq, vecDot, Pi.sub_apply, sq]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 := hsq.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun n => Real.sqrt_sq (norm_nonneg _)

theorem tendsto_flux {a : CoeffField d} {O : Box d} (ha : IsEllipticOn O.toSet a)
    {u w : ℕ → H1Function O.toSet} {u' w' : H1Function O.toSet} (hu : TendstoH1 u u')
    (hw : TendstoH1 w w') :
    Tendsto (fun n => ∫ x in O.toSet, vecDot ((w n).grad x) (matVecMul (a x) ((u n).grad x)))
      atTop (𝓝 (∫ x in O.toSet, vecDot (w'.grad x) (matVecMul (a x) (u'.grad x)))) := by
  have e : ∀ v z : H1Function O.toSet,
      ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (z.grad x)) =
        C3.flux a (C3.toSpace z) (C3.toSpace v) := fun v z => by
    refine integral_congr_ae ?_
    filter_upwards [C3.val_toSpace_grad v, C3.val_toSpace_grad z] with x h1 h2
    simp only [h1, h2]
  simp only [e]
  obtain ⟨C, -, hC⟩ := C3.abs_flux_le ha
  have hz := tendsto_toSpace hu
  have hv := tendsto_toSpace hw
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 := (((tendsto_iff_norm_sub_tendsto_zero.1 hz).const_mul C).mul hv.norm).add
    ((tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul (C * ‖C3.toSpace u'‖))
  rw [mul_zero, zero_mul, mul_zero, add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  have e1 : C3.flux a (C3.toSpace (u n)) (C3.toSpace (w n)) -
      C3.flux a (C3.toSpace u') (C3.toSpace w') =
      C3.flux a (C3.toSpace (u n) - C3.toSpace u') (C3.toSpace (w n)) +
        C3.flux a (C3.toSpace u') (C3.toSpace (w n) - C3.toSpace w') := by
    have a1 := C3.flux_add_left ha (C3.toSpace (u n) - C3.toSpace u') (C3.toSpace u')
      (C3.toSpace (w n))
    have a2 := C3.flux_add_right ha (C3.toSpace u') (C3.toSpace (w n) - C3.toSpace w')
      (C3.toSpace w')
    rw [sub_add_cancel] at a1 a2
    rw [a1, a2]
    ring
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))

/-! ## The growth of `W` -/

theorem convex_closedCell : Convex ℝ (closedCell d) := by
  have e : closedCell d = Set.univ.pi fun _ => Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    ext x
    simp [closedCell, abs_le, Pi.le_def, forall_and]
  rw [e]
  exact convex_pi fun _ _ => convex_Icc _ _

theorem abs_sub_le_of_growth {W : Vec d → Volt m → ℝ} {l₀ l₁ : ℝ} (hW : IsSmoothMap W)
    (hg : HasLinearGrowth (cell d).toBox.closedSet l₀ l₁ W) {x y : Vec d}
    (hx : x ∈ (cell d).toBox.closedSet) (hy : y ∈ (cell d).toBox.closedSet) (a b : Volt m) :
    |W x a - W y b| ≤ |l₁| * (1 + ‖a‖) * ‖x - y‖ + |l₀| * ‖a - b‖ := by
  have h1 : ‖W x a - W y a‖ ≤ (l₁ * (1 + ‖a‖)) * ‖x - y‖ := by
    have hc : Convex ℝ (cell d).toBox.closedSet := by
      rw [cell_closedSet]
      exact convex_closedCell
    exact hc.norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => W y a)
      (fun p _ => (CellB.Composition.hasFDerivAt_space hW p a).differentiableAt)
      (fun p hp => hg.space p hp a) hy hx
  have h2 := CellB.Composition.lip hW hg hy a b
  rw [Real.norm_eq_abs] at h1
  refine (abs_sub_le _ (W y a) _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-! ## The pairing -/

theorem pairing_eq_sum (Λ : CellMap d k) (G f : Terminal d k → Volt m) :
    pairing Λ G f = ∑ i, ∑ x, G x i * (Λ *ᵥ fun y => f y i) x := by
  simp only [pairing, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring

theorem robin_apply [NeZero d] {a : CoeffField d} (ha : IsEllipticOn (cell d).toBox.toSet a)
    {Λ : CellMap d k} (hΛ : IsCellRobinMap a 0 Λ) {f : Terminal d k → ℝ}
    {u : H1Function (cell d).toBox.toSet} {g : Vec d → ℝ}
    (hF : IsForwardExtension (cell d).toBox ((cell d).contacts k (mesh k)⁻¹) a f u g)
    (x : Terminal d k) :
    (Λ *ᵥ f) x = (mesh k)⁻¹ * ∫ y in (cell d).square x, (f x - g y) ∂(cell d).toBox.surface :=
  (RobinEnergy.proof_of (ForwardExtension.proof_of TraceExists.proof TraceUnique.proof
      (TraceOperations.proof_of TraceExists.proof)) d (cell d).toBox cell_nondegenerate a ha
    (Terminal d k) ((cell d).contacts k (mesh k)⁻¹)
        (C6.cell_valid CellContacts.proof 0 k) Λ hΛ f u g
    hF).1 x

/-- The boundary remainder at one point of a square. -/
theorem remainder_pointwise {e l₀ l₁ : ℝ} (he : 0 < e) {G H z g ge : Fin m → ℝ} {Z δ : ℝ}
    (hδ : 0 ≤ δ) (hδsq : δ ^ 2 = ∑ i, (z i - ge i) ^ 2) (hZ : 0 ≤ Z)
    (hZsq : Z ^ 2 = ∑ i, z i ^ 2) (hδi : ∀ i, |z i - ge i| ≤ δ)
    (hGH : ∀ i, |G i - H i| ≤ |l₁| * (1 + Z) * (e / 2) + |l₀| * δ) :
    |∑ i, e⁻¹ * ((G i - H i) * (z i - ge i))| ≤
      m * |l₁| / 4 * √e * (2 + 4 * ∑ i, ((g i - z i) ^ 2 + g i ^ 2)) +
        (m * |l₁| / 4 * √e + m * |l₀|) * ∑ i, e⁻¹ * (z i - ge i) ^ 2 := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.2 he), ← hδsq]
  set β := |l₁| * (1 + Z) * (e / 2) + |l₀| * δ with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h1 : |∑ i, (G i - H i) * (z i - ge i)| ≤ m * (β * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => β * δ) fun i _ => ?_).trans_eq (by simp)
    rw [abs_mul]
    exact mul_le_mul (hGH i) (hδi i) (abs_nonneg _) hβ0
  have h2 : Z ^ 2 ≤ 2 * ∑ i, ((g i - z i) ^ 2 + g i ^ 2) := by
    rw [hZsq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (z i - 2 * g i)]
  have hs : 0 < √e := Real.sqrt_pos.2 he
  have hs2 : √e ^ 2 = e := Real.sq_sqrt he.le
  set S := ∑ i, ((g i - z i) ^ 2 + g i ^ 2) with hS
  have h3 : (1 + Z) * δ ≤ √e / 2 * (2 + 4 * S + e⁻¹ * δ ^ 2) := by
    have h4 : (1 + Z) * δ ≤ √e / 2 * ((1 + Z) ^ 2 + e⁻¹ * δ ^ 2) := by
      have h5 : √e / 2 * ((1 + Z) ^ 2 + e⁻¹ * δ ^ 2) - (1 + Z) * δ =
          (√e * (1 + Z) - δ) ^ 2 / (2 * √e) := by
        rw [← hs2, Real.sqrt_sq hs.le]
        field_simp
        ring
      have h6 : 0 ≤ (√e * (1 + Z) - δ) ^ 2 / (2 * √e) := by positivity
      linarith
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : (1 + Z) ^ 2 ≤ 2 + 4 * S := by nlinarith [sq_nonneg (Z - 1)]
    linarith
  refine (mul_le_mul_of_nonneg_left h1 (inv_pos.2 he).le).trans ?_
  have e1 : e⁻¹ * (m * (β * δ)) = m * |l₁| / 2 * ((1 + Z) * δ) + m * |l₀| * (e⁻¹ * δ ^ 2) := by
    rw [hβ]
    field_simp
  rw [e1]
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m : ℝ) * |l₁| / 2 by positivity)
  linarith

theorem remainder_tendsto {l₀ l₁ : ℝ} {g : Fin m → Vec d → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (cell d).toBox.surface)
    (z : ∀ k, Terminal d k → Volt m) (ge : ℕ → Fin m → Vec d → ℝ)
    (hge : ∀ k i, MemLp (ge k i) 2 (cell d).toBox.surface)
    (G : ∀ k, Terminal d k → Fin m → ℝ) (H : ℕ → Fin m → Vec d → ℝ)
    (hH : ∀ k i, MemLp (H k i) 2 (cell d).toBox.surface)
    (hGH : ∀ k (x : Terminal d k), ∀ y ∈ (cell d).square x, ∀ i, |G k x i - H k i y| ≤
      |l₁| * (1 + ‖z k x‖) * (mesh k / 2) + |l₀| * ‖z k x - voltOf (ge k) y‖)
    (hA : ∀ i, Tendsto (fun k => ∑ x : Terminal d k, (mesh k)⁻¹ *
      ∫ y in (cell d).square x, (g i y - z k x i) ^ 2 ∂(cell d).toBox.surface) atTop (𝓝 0))
    (hD : ∀ i, Tendsto (fun k => ∑ x : Terminal d k, (mesh k)⁻¹ *
      ∫ y in (cell d).square x, (z k x i - ge k i y) ^ 2 ∂(cell d).toBox.surface) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i, ∑ x : Terminal d k, (mesh k)⁻¹ *
      ∫ y in (cell d).square x, (G k x i - H k i y) * (z k x i - ge k i y)
        ∂(cell d).toBox.surface) atTop (𝓝 0) := by
  set σ := (cell d).toBox.surface with hσ
  set c₁ := (m : ℝ) * |l₁| / 4 with hc₁
  set c₂ := (m : ℝ) * |l₀| with hc₂
  set A : ℕ → Fin m → ℝ := fun k i => ∑ x : Terminal d k, (mesh k)⁻¹ *
    ∫ y in (cell d).square x, (g i y - z k x i) ^ 2 ∂σ with hAdef
  set D : ℕ → Fin m → ℝ := fun k i => ∑ x : Terminal d k, (mesh k)⁻¹ *
    ∫ y in (cell d).square x, (z k x i - ge k i y) ^ 2 ∂σ with hDdef
  have hbound : Tendsto (fun k => c₁ * √(mesh k) *
        (2 * σ.real Set.univ + 4 * ∑ i, (mesh k * A k i + ∫ y, g i y ^ 2 ∂σ)) +
      (c₁ * √(mesh k) + c₂) * ∑ i, D k i) atTop (𝓝 0) := by
    have hs : Tendsto (fun k => √(mesh k)) atTop (𝓝 0) := by
      have h := (tendsto_mesh).sqrt
      rwa [Real.sqrt_zero] at h
    have hAs : Tendsto (fun k => 2 * σ.real Set.univ +
        4 * ∑ i, (mesh k * A k i + ∫ y, g i y ^ 2 ∂σ)) atTop
        (𝓝 (2 * σ.real Set.univ + 4 * ∑ i, (0 * 0 + ∫ y, g i y ^ 2 ∂σ))) :=
      ((tendsto_finsetSum _ fun i _ => (tendsto_mesh.mul (hA i)).add_const _).const_mul
        4).const_add _
    have hDs := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hD i
    rw [Finset.sum_const_zero] at hDs
    have h := ((hs.const_mul c₁).mul hAs).add (((hs.const_mul c₁).add_const c₂).mul hDs)
    simpa only [mul_zero, zero_mul, zero_add, add_zero] using h
  refine squeeze_zero_norm (fun k => ?_) hbound
  have hm := C6.mesh_pos k
  set q : Terminal d k → Vec d → ℝ := fun x y =>
    c₁ * √(mesh k) * (2 + 4 * ∑ i, ((g i y - z k x i) ^ 2 + g i y ^ 2)) +
      (c₁ * √(mesh k) + c₂) * ∑ i, (mesh k)⁻¹ * (z k x i - ge k i y) ^ 2 with hq
  have j1 : ∀ (x : Terminal d k) i, Integrable (fun y => (g i y - z k x i) ^ 2) σ := fun x i =>
    ((hg i).sub (memLp_const _)).integrable_sq
  have j2 : ∀ i, Integrable (fun y => g i y ^ 2) σ := fun i => (hg i).integrable_sq
  have j3 : ∀ (x : Terminal d k) i,
      Integrable (fun y => (mesh k)⁻¹ * (z k x i - ge k i y) ^ 2) σ := fun x i =>
    (((memLp_const _).sub (hge k i)).integrable_sq).const_mul _
  have j4 : ∀ (x : Terminal d k) i, Integrable
      (fun y => (G k x i - H k i y) * (z k x i - ge k i y)) σ := fun x i =>
    ((memLp_const _).sub (hH k i)).integrable_mul ((memLp_const _).sub (hge k i))
  have j5 : ∀ x : Terminal d k, Integrable (fun y => ∑ i, ((g i y - z k x i) ^ 2 + g i y ^ 2)) σ :=
    fun x => integrable_finsetSum _ fun i _ => (j1 x i).add (j2 i)
  have j6 : ∀ x : Terminal d k,
      Integrable (fun y => c₁ * √(mesh k) * (2 + 4 * ∑ i, ((g i y - z k x i) ^ 2 + g i y ^ 2))) σ :=
    fun x => ((integrable_const (2 : ℝ)).add ((j5 x).const_mul 4)).const_mul _
  have j7 : ∀ x : Terminal d k, Integrable
      (fun y => (c₁ * √(mesh k) + c₂) * ∑ i, (mesh k)⁻¹ * (z k x i - ge k i y) ^ 2) σ :=
    fun x => (integrable_finsetSum _ fun i _ => j3 x i).const_mul _
  have hqi : ∀ x, Integrable (q x) σ := fun x => (j6 x).add (j7 x)
  have hx : ∀ x : Terminal d k, |∑ i, (mesh k)⁻¹ *
        ∫ y in (cell d).square x, (G k x i - H k i y) * (z k x i - ge k i y) ∂σ| ≤
      ∫ y in (cell d).square x, q x y ∂σ := by
    intro x
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => ((j4 x i).const_mul _).restrict, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hqi x).restrict ?_
    filter_upwards [ae_restrict_mem (square_measurableSet x)] with y hy
    have hsq : ∀ v : Volt m, ‖v‖ ^ 2 = ∑ i, v i ^ 2 := fun v => by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    exact remainder_pointwise hm (norm_nonneg _) (hsq _) (norm_nonneg _) (hsq _)
      (fun i => PiLp.norm_apply_le (z k x - voltOf (ge k) y) i) (hGH k x y hy)
  have hsum : ∑ x : Terminal d k, ∫ y in (cell d).square x, q x y ∂σ =
      c₁ * √(mesh k) * (2 * σ.real Set.univ + 4 * ∑ i, (mesh k * A k i + ∫ y, g i y ^ 2 ∂σ)) +
        (c₁ * √(mesh k) + c₂) * ∑ i, D k i := by
    have h1 : ∀ x : Terminal d k, ∫ y in (cell d).square x, q x y ∂σ =
        c₁ * √(mesh k) * (2 * (∫ _ in (cell d).square x, (1 : ℝ) ∂σ) +
          4 * ∑ i, ((∫ y in (cell d).square x, (g i y - z k x i) ^ 2 ∂σ) +
            ∫ y in (cell d).square x, g i y ^ 2 ∂σ)) +
        (c₁ * √(mesh k) + c₂) * ∑ i, (mesh k)⁻¹ *
          ∫ y in (cell d).square x, (z k x i - ge k i y) ^ 2 ∂σ := by
      intro x
      rw [integral_add (j6 x).restrict (j7 x).restrict, integral_const_mul, integral_const_mul,
        integral_add (integrable_const _) ((j5 x).const_mul 4).restrict, integral_const_mul,
        integral_finsetSum (f := fun i y => (g i y - z k x i) ^ 2 + g i y ^ 2) _
          fun i _ => ((j1 x i).add (j2 i)).restrict,
        integral_finsetSum _ fun i _ => (j3 x i).restrict]
      simp only [integral_add (j1 x _).restrict (j2 _).restrict, integral_const_mul,
        integral_const, smul_eq_mul, mul_one]
      ring_nf
    have h2 : ∑ x : Terminal d k, (∫ _ in (cell d).square x, (1 : ℝ) ∂σ) = σ.real Set.univ := by
      rw [sum_square (integrable_const _), integral_const, smul_eq_mul, mul_one]
    have h3 : ∀ i, ∑ x : Terminal d k, ∫ y in (cell d).square x, (g i y - z k x i) ^ 2 ∂σ =
        mesh k * A k i := fun i => by
      rw [hAdef]
      dsimp only
      rw [← Finset.mul_sum, mul_inv_cancel_left₀ hm.ne']
    have h4 : ∀ i, ∑ x : Terminal d k, ∫ y in (cell d).square x, g i y ^ 2 ∂σ =
        ∫ y, g i y ^ 2 ∂σ := fun i => sum_square (j2 i)
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2]
    congr 1
    · congr 3
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_add_distrib, h3, h4]
    · rw [Finset.sum_comm]
  rw [Finset.sum_comm, ← hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (Real.norm_eq_abs _).le.trans (hx x))

end HDHC.CellB.ContactRefinement
