module

public import HDHC.Bridge.Basic
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Proofs.Cell.PatchPairing.Elliptic
public import HDHC.Proofs.Cell.TraceZero.Limits
public import HDHC.Statements.Cell.TraceExists
public import HDHC.Statements.Cell.TraceOperations
public import Homogenization.Sobolev.Foundations.PoincareMeanZero
public import Homogenization.Sobolev.H1.Algebra.H1Function

/-!
# Traces: linearity, uniqueness, sign and coercivity

The facts on traces used in (3.7) and in the coercivity of Lemma R1(a).
-/

public section

open MeasureTheory Set

namespace HDHC.C6

variable {d : ℕ} {O : Box d} {X : Type*}

theorem isFiniteMeasure_box (O : Box d) : IsFiniteMeasure (volume.restrict O.toSet) :=
  ⟨by simpa using O.volume_ne_top.lt_top⟩

/-- A linear combination of functions of `H¹(U)`. -/
theorem exists_h1_sum {U : Set (Vec d)} (s : Finset X) (c : X → ℝ) (u : X → H1Function U) :
    ∃ w : H1Function U, (w.toFun = fun y => ∑ x ∈ s, c x * (u x).toFun y) ∧
      w.grad = fun y => ∑ x ∈ s, c x • (u x).grad y := by
  have h : ∃ w : Homogenization.H1Function U,
      (w.toFun = fun y => ∑ x ∈ s, c x * (u x).toFun y) ∧
        w.grad = fun y => ∑ x ∈ s, c x • (u x).grad y := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp only [Finset.sum_empty]; rfl,
        by simp only [Finset.sum_empty]; rfl⟩
    | insert x s hx ih =>
      obtain ⟨w, h1, h2⟩ := ih
      refine ⟨c x • (u x).toLib + w, ?_, ?_⟩
      · funext y
        rw [Finset.sum_insert hx]
        change c x * (u x).toFun y + w.toFun y = _
        rw [h1]
      · funext y
        rw [Finset.sum_insert hx]
        change c x • (u x).grad y + w.grad y = _
        rw [h2]
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨H1Function.ofLib w, h1, h2⟩

theorem isFiniteMeasure_surface (O : Box d) : IsFiniteMeasure O.surface := by
  unfold Box.surface
  have := fun i t => Box.isFiniteMeasure_faceMeasure O i t
  infer_instance

theorem abs_outerNormal_le (O : Box d) (x : Vec d) (i : Fin d) : |O.outerNormal x i| ≤ 1 := by
  unfold Box.outerNormal
  split_ifs <;> simp

theorem memLp_outer (hO : O.IsNondegenerate) {Φ : Vec d → Vec d} (hΦ : Continuous Φ) :
    MemLp (fun x => vecDot (Φ x) (O.outerNormal x)) 2 O.surface := by
  refine memLp_finsetSum _ fun i _ => ?_
  have hm : Measurable fun x => O.outerNormal x i := by
    unfold Box.outerNormal
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const (Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const
        measurable_const)
  have h1 : MemLp (fun x => Φ x i) 2 O.surface :=
    O.memLp_surface_of_continuousOn hO ((continuous_apply i).comp hΦ).continuousOn 2
  have htop : MemLp (fun x => O.outerNormal x i) ⊤ O.surface :=
    memLp_top_of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => abs_outerNormal_le O x i)
  exact (MemLp.fun_mul (r := 2) htop h1).ae_eq (ae_of_all _ fun x => mul_comm _ _)

theorem integrable_green (u : H1Function O.toSet) {Φ : Vec d → Vec d}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    Integrable (fun x => u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x))
      (volume.restrict O.toSet) := by
  have := isFiniteMeasure_box O
  have hmem : ∀ f : Vec d → ℝ, Continuous f → MemLp f 2 (volume.restrict O.toSet) := by
    intro f hf
    obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
    exact hC x (O.toSet_subset_closedSet hx)
  refine Integrable.add (u.memL2.integrable_mul (hmem _ (CellC2.continuous_divergence hΦ))) ?_
  exact integrable_vecDot u.gradMemL2 fun i => hmem _ ((continuous_apply i).comp hΦ.continuous)

/-- The trace is linear. -/
theorem isTrace_sum (hO : O.IsNondegenerate) (s : Finset X) (c : X → ℝ)
    {u : X → H1Function O.toSet} {g : X → Vec d → ℝ} (h : ∀ x ∈ s, IsTrace O (u x) (g x))
    {w : H1Function O.toSet} (h1 : w.toFun = fun y => ∑ x ∈ s, c x * (u x).toFun y)
    (h2 : w.grad = fun y => ∑ x ∈ s, c x • (u x).grad y) :
    IsTrace O w fun y => ∑ x ∈ s, c x * g x y := by
  refine ⟨memLp_finsetSum _ fun x hx => (h x hx).memL2.const_mul _, fun Φ hΦ => ?_⟩
  have e1 : ∀ y, w.toFun y * divergence Φ y + vecDot (w.grad y) (Φ y) =
      ∑ x ∈ s, c x * ((u x).toFun y * divergence Φ y + vecDot ((u x).grad y) (Φ y)) := by
    intro y
    have e : vecDot (w.grad y) (Φ y) = ∑ x ∈ s, c x * vecDot ((u x).grad y) (Φ y) := by
      rw [h2]
      change (∑ x ∈ s, c x • (u x).grad y) ⬝ᵥ Φ y = ∑ x ∈ s, c x * ((u x).grad y ⬝ᵥ Φ y)
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun x _ => smul_dotProduct _ _ _
    rw [e, h1, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∀ y, (∑ x ∈ s, c x * g x y) * vecDot (Φ y) (O.outerNormal y) =
      ∑ x ∈ s, c x * (g x y * vecDot (Φ y) (O.outerNormal y)) := by
    intro y
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have i1 : ∀ x ∈ s, Integrable (fun y => c x * ((u x).toFun y * divergence Φ y +
      vecDot ((u x).grad y) (Φ y))) (volume.restrict O.toSet) := fun x _ =>
    (integrable_green (u x) hΦ).const_mul _
  have i2 : ∀ x ∈ s, Integrable (fun y => c x * (g x y * vecDot (Φ y) (O.outerNormal y)))
      O.surface := fun x hx =>
    ((h x hx).memL2.integrable_mul (memLp_outer hO hΦ.continuous)).const_mul _
  rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2),
    integral_finsetSum _ i1, integral_finsetSum _ i2]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_const_mul, integral_const_mul, (h x hx).green Φ hΦ]

theorem isTrace_neg (hO : O.IsNondegenerate) {u w : H1Function O.toSet} {g : Vec d → ℝ}
    (h : IsTrace O u g) (h1 : w.toFun = fun y => -u.toFun y) (h2 : w.grad = fun y => -u.grad y) :
    IsTrace O w fun y => -g y := by
  have := isTrace_sum hO (Finset.univ : Finset Unit) (fun _ => -1) (u := fun _ => u)
    (g := fun _ => g) (fun _ _ => h) (w := w) (by simp [h1]) (by simp [h2])
  simpa using this

/-- A function of `H¹` that vanishes almost everywhere has zero trace. -/
theorem trace_eq_zero (hTE : TraceExists.Stmt) (hO : O.IsNondegenerate) {u : H1Function O.toSet}
    {g : Vec d → ℝ} (h : IsTrace O u g) (h1 : u.toFun =ᵐ[volume.restrict O.toSet] 0)
    (h2 : u.grad =ᵐ[volume.restrict O.toSet] 0) : g =ᵐ[O.surface] 0 := by
  obtain ⟨c, hc⟩ := (hTE d O hO).2
  have hb := hc u g h 1 one_pos le_rfl
  have z1 : ∫ x in O.toSet, u.toFun x ^ 2 = 0 :=
    integral_eq_zero_of_ae (h1.mono fun x hx => by simp [hx])
  have z2 : ∫ x in O.toSet, vecNormSq (u.grad x) = 0 :=
    integral_eq_zero_of_ae (h2.mono fun x hx => by simp [hx, vecNormSq, vecDot])
  rw [z1, z2] at hb
  simp only [mul_zero, add_zero] at hb
  have h0 : ∫ x, g x ^ 2 ∂O.surface = 0 := le_antisymm hb (integral_nonneg fun _ => sq_nonneg _)
  refine ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h.memL2.integrable_sq).1
    h0).mono fun x hx => ?_
  exact pow_eq_zero_iff two_ne_zero |>.1 hx

/-- The trace depends only on the function up to null sets. -/
theorem trace_ae_eq (hTE : TraceExists.Stmt) (hO : O.IsNondegenerate) {u v : H1Function O.toSet}
    {g h : Vec d → ℝ} (hu : IsTrace O u g) (hv : IsTrace O v h)
    (h1 : u.toFun =ᵐ[volume.restrict O.toSet] v.toFun)
    (h2 : u.grad =ᵐ[volume.restrict O.toSet] v.grad) : g =ᵐ[O.surface] h := by
  obtain ⟨w, w1, w2⟩ := exists_h1_sum (Finset.univ : Finset Bool)
    (fun b => cond b 1 (-1)) (fun b => cond b u v)
  have htr := isTrace_sum hO Finset.univ (fun b => cond b (1 : ℝ) (-1))
    (u := fun b => cond b u v) (g := fun b => cond b g h)
    (fun b _ => by cases b <;> assumption) w1 w2
  have hz := trace_eq_zero hTE hO htr (by
      rw [w1]
      filter_upwards [h1] with x hx
      simp [hx]) (by
      rw [w2]
      filter_upwards [h2] with x hx
      simp [hx])
  filter_upwards [hz] with x hx
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Pi.zero_apply] at hx
  linarith

/-- The trace of a nonnegative function is nonnegative. -/
theorem trace_nonneg (hTE : TraceExists.Stmt) (hTO : TraceOperations.Stmt)
    (hO : O.IsNondegenerate) {u : H1Function O.toSet} {g : Vec d → ℝ} (h : IsTrace O u g)
    (h0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ u.toFun x) : ∀ᵐ x ∂O.surface, 0 ≤ g x := by
  obtain ⟨w, w1, w2⟩ := exists_h1_sum (Finset.univ : Finset Unit) (fun _ => -1) (fun _ => u)
  have hw := isTrace_neg hO h (w := w) (by simp [w1]) (by simp [w2])
  obtain ⟨v, v1, v2, hv⟩ := (hTO d O hO w _ hw).2 0
  have hwle : ∀ᵐ x ∂volume.restrict O.toSet, ¬0 < w.toFun x := by
    filter_upwards [h0] with x hx
    rw [w1]
    simpa using hx
  have hz := trace_eq_zero hTE hO hv (by
      filter_upwards [hwle] with x hx
      rw [v1, sub_zero, max_eq_right (not_lt.1 hx), Pi.zero_apply]) (by
      filter_upwards [hwle] with x hx
      rw [v2]
      exact indicator_of_notMem (show x ∉ {y | (0 : ℝ) < w.toFun y} from hx) w.grad)
  filter_upwards [hz] with x hx
  have h1 : max (-g x - 0) 0 = 0 := hx
  have h2 := le_max_left (-g x - 0) 0
  linarith

theorem norm_toLp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_mul_natCast h0]
  norm_num

theorem norm_Lp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := norm_toLp_sq (Lp.memLp f)
  rwa [Lp.toLp_coeFn] at h

theorem norm_le_vecNormSq (v : Vec d) : ‖v‖ ^ 2 ≤ vecNormSq v := by
  have h0 : 0 ≤ vecNormSq v := vecNormSq_nonneg v
  have h : ‖v‖ ≤ √(vecNormSq v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt h0)

theorem memLp_vecNorm {μ : Measure (Vec d)} {f : Vec d → Vec d}
    (hf : ∀ i, MemLp (fun x => f x i) 2 μ) :
    Integrable (fun x => vecNormSq (f x)) μ :=
  integrable_vecDot hf hf

/-- The Poincaré inequality of the box, with the trace in place of the mean. -/
theorem exists_coercive [NeZero d] (hO : O.IsNondegenerate) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function O.toSet) (g : Vec d → ℝ), IsTrace O u g →
      ∫ x in O.toSet, u.toFun x ^ 2 ≤
        C * ((∫ x, g x ^ 2 ∂O.surface) + ∫ x in O.toSet, vecNormSq (u.grad x)) := by
  have hfin := isFiniteMeasure_box O
  have : IsFiniteMeasure (Homogenization.volumeMeasureOn O.toSet) := hfin
  have hdom : Homogenization.IsOpenBoundedConvexDomain O.toSet := by
    refine ⟨O.isOpen_toSet, ?_, ?_⟩
    · exact Homogenization.Bornology.IsBounded.isBoundedDomain
        (O.isCompact_closedSet.isBounded.subset O.toSet_subset_closedSet)
    · rw [O.toSet_eq_pi]
      exact convex_pi fun _ _ => convex_Ioo _ _
  obtain ⟨CP, hCP0, hCP⟩ :=
    Homogenization.exists_poincare_constant_of_isOpenBoundedConvexDomain hdom
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ with hi0
  set L : ℝ := O.hi i0 - O.lo i0 with hL
  have hL0 : 0 ≤ L := sub_nonneg.2 (hO i0).le
  set V : ℝ := volume.real O.toSet with hV
  set S : ℝ := O.surface.real univ with hS
  have hV0 : 0 < V := by
    have h1 : volume O.toSet ≠ 0 := by
      have hne : O.toSet.Nonempty := by
        refine ⟨fun i => (O.lo i + O.hi i) / 2, fun i => ?_⟩
        have := hO i
        constructor <;> linarith
      exact (O.isOpen_toSet.measure_pos volume hne).ne'
    exact ENNReal.toReal_pos h1 O.volume_ne_top
  set C : ℝ := 2 * CP ^ 2 + 4 * V * (L ^ 2 * S) / V ^ 2 + 4 * V * (L ^ 2 * V) / V ^ 2 with hC
  have hS0 : 0 ≤ S := measureReal_nonneg
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun u g hu => ?_⟩
  have : IsFiniteMeasure O.surface := isFiniteMeasure_surface O
  set G : ℝ := ∫ x, g x ^ 2 ∂O.surface with hG
  set D : ℝ := ∫ x in O.toSet, vecNormSq (u.grad x) with hD
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ D := integral_nonneg fun _ => vecNormSq_nonneg _
  set m : ℝ := V⁻¹ * ∫ x in O.toSet, u.toFun x with hm
  -- the mean-zero part
  have h1 : ∫ x in O.toSet, (u.toFun x - m) ^ 2 ≤ CP ^ 2 * D := by
    set w := u.toLib.toMeanZero with hw
    have hwf : ∀ x, w.toH1Function.toFun x = u.toFun x - m := by
      intro x
      change u.toFun x - _ = _
      congr 1
    have hp := hCP w
    have e1 : w.valueL2Norm ^ 2 = ∫ x in O.toSet, (u.toFun x - m) ^ 2 := by
      have h := norm_toLp_sq w.toH1Function.memL2
      refine h.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      change ‖w.toH1Function.toFun x‖ ^ 2 = _
      rw [hwf, Real.norm_eq_abs, sq_abs]
    have e2 : w.gradientL2Norm ^ 2 ≤ D := by
      have hg : MemLp u.grad 2 (volume.restrict O.toSet) := memLp_pi_iff.2 u.gradMemL2
      have h : w.gradientL2Norm ^ 2 = ∫ x in O.toSet, ‖u.grad x‖ ^ 2 := by
        change ‖w.toH1Function.gradToVectorL2‖ ^ 2 = _
        rw [norm_Lp_sq]
        refine integral_congr_ae ?_
        filter_upwards [w.toH1Function.coeFn_gradToVectorL2] with x hx
        rw [hx]
        change ‖(u.toLib.addConst _).grad x‖ ^ 2 = _
        rw [Homogenization.H1Function.grad_addConst]
        rfl
      rw [h]
      exact integral_mono hg.norm.integrable_sq (memLp_vecNorm u.gradMemL2)
        fun x => norm_le_vecNormSq _
    rw [← e1]
    refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
  -- the mean, from Green's formula
  set Φ : Vec d → Vec d := fun x => Pi.single i0 (x i0 - O.lo i0) with hΦ
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    refine contDiff_pi.2 fun i => ?_
    by_cases h : i = i0
    · subst h
      simp only [hΦ, Pi.single_eq_same]
      exact (contDiff_apply ℝ ℝ i0).sub contDiff_const
    · simp only [hΦ, Pi.single_eq_of_ne h]
      exact contDiff_const
  have hdiv : ∀ x, divergence Φ x = 1 := by
    intro x
    have hf : HasFDerivAt Φ
        ((ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i0).comp
          (ContinuousLinearMap.proj i0)) x := by
      have e : Φ = fun x => (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i0).comp
          (ContinuousLinearMap.proj i0) x - Pi.single i0 (O.lo i0) := by
        funext y
        simp [hΦ, Pi.single_sub]
      rw [e]
      exact (ContinuousLinearMap.hasFDerivAt _).sub_const _
    unfold divergence
    rw [hf.fderiv, Finset.sum_eq_single i0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hbox : ∀ x ∈ O.closedSet, |x i0 - O.lo i0| ≤ L := by
    intro x hx
    rw [abs_of_nonneg (sub_nonneg.2 (hx i0).1)]
    exact sub_le_sub_right (hx i0).2 _
  have h2 : |∫ x in O.toSet, u.toFun x| ≤ L * (√S * √G) + L * (√V * √D) := by
    have hg := hu.green Φ hΦs
    have i1 : Integrable u.toFun (volume.restrict O.toSet) := u.memL2.integrable one_le_two
    have i2 : Integrable (fun x => vecDot (u.grad x) (Φ x)) (volume.restrict O.toSet) := by
      have h := integrable_green u hΦs
      simp only [hdiv, mul_one] at h
      refine (h.sub i1).congr (ae_of_all _ fun x => ?_)
      change u.toFun x + _ - u.toFun x = _
      ring
    simp only [hdiv, mul_one] at hg
    rw [integral_add i1 i2] at hg
    have b1 : |∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface| ≤ L * (√S * √G) := by
      have h1L : MemLp (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal 2) O.surface := memLp_const 1
      have hi : Integrable (fun x => L * |g x|) O.surface :=
        ((hu.memL2.integrable one_le_two).abs).const_mul _
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hi ?_).trans ?_
      · filter_upwards [Box.ae_surface_mem_boundary hO] with x hx
        have e : vecDot (Φ x) (O.outerNormal x) = (x i0 - O.lo i0) * O.outerNormal x i0 := by
          change Φ x ⬝ᵥ O.outerNormal x = _
          rw [hΦ, single_dotProduct]
        have hn := abs_outerNormal_le O x i0
        rw [Real.norm_eq_abs, e, abs_mul, abs_mul, mul_comm L]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (mul_le_mul (hbox x hx.1) hn (abs_nonneg _) hL0).trans_eq (mul_one L)
      · rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hL0
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := O.surface) (f := fun _ => (1 : ℝ)) (g := g)
          Real.HolderConjugate.two_two h1L (by simpa using hu.memL2)
        simp only [norm_one, one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
          Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        exact h
    have b2 : |∫ x in O.toSet, vecDot (u.grad x) (Φ x)| ≤ L * (√V * √D) := by
      have hg2 : MemLp u.grad 2 (volume.restrict O.toSet) := memLp_pi_iff.2 u.gradMemL2
      have hi : Integrable (fun x => L * ‖u.grad x‖) (volume.restrict O.toSet) :=
        (hg2.integrable one_le_two).norm.const_mul _
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hi ?_).trans ?_
      · filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
        have e : vecDot (u.grad x) (Φ x) = u.grad x i0 * (x i0 - O.lo i0) := by
          change u.grad x ⬝ᵥ Φ x = _
          rw [hΦ, dotProduct_single]
        rw [e, norm_mul, mul_comm L]
        refine mul_le_mul (norm_le_pi_norm (u.grad x) i0) ?_ (norm_nonneg _) (norm_nonneg _)
        exact hbox x (O.toSet_subset_closedSet hx)
      · rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hL0
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict O.toSet)
          (f := fun _ => (1 : ℝ)) (g := fun x => ‖u.grad x‖) Real.HolderConjugate.two_two
          (memLp_const 1) (by simpa using hg2.norm)
        simp only [norm_one, one_mul, norm_norm, one_pow, integral_const,
          measureReal_restrict_apply_univ, smul_eq_mul, mul_one, Real.rpow_two,
          ← Real.sqrt_eq_rpow, ← hV] at h
        refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
        exact integral_mono hg2.norm.integrable_sq (memLp_vecNorm u.gradMemL2)
          fun x => norm_le_vecNormSq _
    have e : ∫ x in O.toSet, u.toFun x =
        (∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface) -
          ∫ x in O.toSet, vecDot (u.grad x) (Φ x) := by linarith
    rw [e]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  -- the sum
  have h3 : ∫ x in O.toSet, u.toFun x ^ 2 ≤
      2 * (∫ x in O.toSet, (u.toFun x - m) ^ 2) + 2 * (m ^ 2 * V) := by
    have i0' : Integrable (fun x => (u.toFun x - m) ^ 2) (volume.restrict O.toSet) :=
      (u.memL2.sub (memLp_const m)).integrable_sq
    have i1 : Integrable (fun _ : Vec d => 2 * m ^ 2) (volume.restrict O.toSet) :=
      integrable_const _
    have i2 : Integrable (fun x => 2 * (u.toFun x - m) ^ 2 + 2 * m ^ 2)
        (volume.restrict O.toSet) := (i0'.const_mul 2).add i1
    refine (integral_mono u.memL2.integrable_sq i2 fun x => ?_).trans_eq ?_
    · change u.toFun x ^ 2 ≤ 2 * (u.toFun x - m) ^ 2 + 2 * m ^ 2
      nlinarith only [sq_nonneg (u.toFun x - 2 * m)]
    · rw [integral_add (i0'.const_mul 2) i1, integral_const_mul, integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul, ← hV]
      ring
  have h4 : (∫ x in O.toSet, u.toFun x) ^ 2 ≤ 2 * (L ^ 2 * S) * G + 2 * (L ^ 2 * V) * D := by
    have h5 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h5
    refine h5.trans ?_
    have h6 : (L * (√S * √G)) ^ 2 = L ^ 2 * S * G := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hG0]; ring
    have h7 : (L * (√V * √D)) ^ 2 = L ^ 2 * V * D := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hV0.le, Real.sq_sqrt hD0]; ring
    nlinarith only [h6, h7, sq_nonneg (L * (√S * √G) - L * (√V * √D))]
  have h8 : m ^ 2 * V = (∫ x in O.toSet, u.toFun x) ^ 2 / V := by
    rw [hm]
    field_simp
  have h9 : m ^ 2 * V ≤ (2 * (L ^ 2 * S) * G + 2 * (L ^ 2 * V) * D) / V := by
    rw [h8]
    exact div_le_div_of_nonneg_right h4 hV0.le
  have h10 : 2 * ((2 * (L ^ 2 * S) * G + 2 * (L ^ 2 * V) * D) / V) =
      4 * V * (L ^ 2 * S) / V ^ 2 * G + 4 * V * (L ^ 2 * V) / V ^ 2 * D := by
    field_simp
    ring
  have n1 : 0 ≤ 2 * CP ^ 2 * G := by positivity
  have n2 : 0 ≤ 4 * V * (L ^ 2 * S) / V ^ 2 * D := by positivity
  have n3 : 0 ≤ 4 * V * (L ^ 2 * V) / V ^ 2 * G := by positivity
  have e3 : C * (G + D) = 2 * CP ^ 2 * D + (4 * V * (L ^ 2 * S) / V ^ 2 * G +
      4 * V * (L ^ 2 * V) / V ^ 2 * D) + (2 * CP ^ 2 * G + 4 * V * (L ^ 2 * S) / V ^ 2 * D +
        4 * V * (L ^ 2 * V) / V ^ 2 * G) := by rw [hC]; ring
  rw [e3, ← h10]
  linarith only [h1, h3, h9, n1, n2, n3]

end HDHC.C6
