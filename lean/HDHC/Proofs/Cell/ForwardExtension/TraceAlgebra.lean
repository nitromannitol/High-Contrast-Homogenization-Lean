module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Defs.SanityField
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Linear algebra of traces and of forward extensions

Helpers for `HDHC.ForwardExtension.Stmt`. The predicate `IsTrace` depends only on the classes of
`u`, `∇u` and `g`, is linear, and holds for the constants. The predicate `IsForwardExtension` is
linear in the data `(f, u, g)`. Other packets may use these.
-/

public section

open MeasureTheory

namespace HDHC.C3

variable {d : ℕ}

/-! ## Square integrable functions on a box and on its boundary -/

theorem memLp_box (O : Box d) {f : Vec d → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict O.toSet) := by
  have : IsFiniteMeasure (volume.restrict O.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 O.volume_ne_top⟩
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
  exact hC x (O.toSet_subset_closedSet hx)

theorem memLp_surface (O : Box d) (hO : O.IsNondegenerate) {f : Vec d → ℝ}
    (hf : Continuous f) : MemLp f 2 O.surface := by
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [O.ae_surface_mem_boundary hO] with x hx
  exact hC x hx.1

theorem measurable_outerNormal (O : Box d) (i : Fin d) :
    Measurable fun x => O.outerNormal x i := by
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  · exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem memLp_normalComponent (O : Box d) (hO : O.IsNondegenerate) {Φ : Vec d → Vec d}
    (hΦ : Continuous Φ) : MemLp (fun x => vecDot (Φ x) (O.outerNormal x)) 2 O.surface := by
  have h : ∀ i : Fin d, MemLp (fun x => Φ x i * O.outerNormal x i) 2 O.surface := by
    intro i
    have hi : Continuous fun x => Φ x i := (continuous_apply i).comp hΦ
    refine (memLp_surface O hO hi).of_le
      (hi.measurable.mul (measurable_outerNormal O i)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h1 : ‖O.outerNormal x i‖ ≤ 1 := by
      unfold Box.outerNormal
      split_ifs <;> norm_num
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  exact memLp_finsetSum Finset.univ fun i _ => h i

theorem continuous_divergence {Φ : Vec d → Vec d} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    Continuous (divergence Φ) := by
  have h : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp (h.clm_apply continuous_const)

private theorem integrable_green (O : Box d) (u : H1Function O.toSet) {Φ : Vec d → Vec d}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    Integrable (fun x => u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x))
      (volume.restrict O.toSet) := by
  refine (u.memL2.integrable_mul (memLp_box O (continuous_divergence hΦ))).add ?_
  exact integrable_finsetSum _ fun i _ =>
    (u.gradMemL2 i).integrable_mul (memLp_box O ((continuous_apply i).comp hΦ.continuous))

/-! ## Traces -/

theorem isTrace_congr {O : Box d} {u v : H1Function O.toSet} {g h : Vec d → ℝ}
    (hu : IsTrace O u g) (h1 : u.toFun =ᵐ[volume.restrict O.toSet] v.toFun)
    (h2 : u.grad =ᵐ[volume.restrict O.toSet] v.grad) (h3 : g =ᵐ[O.surface] h) :
    IsTrace O v h := by
  refine ⟨hu.memL2.ae_eq h3, fun Φ hΦ => ?_⟩
  have e1 : ∫ x in O.toSet, (v.toFun x * divergence Φ x + vecDot (v.grad x) (Φ x)) =
      ∫ x in O.toSet, (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx hx'
    rw [hx, hx']
  have e2 : ∫ x, h x * vecDot (Φ x) (O.outerNormal x) ∂O.surface =
      ∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
    refine integral_congr_ae ?_
    filter_upwards [h3] with x hx
    rw [hx]
  rw [e1, e2]
  exact hu.green Φ hΦ

/-- The sum of two functions of `H¹`. -/
@[expose] def add {U : Set (Vec d)} (u v : H1Function U) : H1Function U where
  toFun x := u.toFun x + v.toFun x
  grad x := u.grad x + v.grad x
  memL2 := u.memL2.add v.memL2
  gradMemL2 i := (u.gradMemL2 i).add (v.gradMemL2 i)
  hasWeakGradient i φ hφ hc hs := by
    have h1 := u.hasWeakGradient i φ hφ hc hs
    have h2 := v.hasWeakGradient i φ hφ hc hs
    have hφ2 : MemLp φ 2 (volume.restrict U) :=
      (hφ.continuous.memLp_of_hasCompactSupport hc).restrict U
    have hd : MemLp (fun x => (fderiv ℝ φ x) (Pi.single i 1)) 2 (volume.restrict U) :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ _)).restrict U
    have e1 : ∫ x in U, (u.toFun x + v.toFun x) * (fderiv ℝ φ x) (Pi.single i 1) =
        (∫ x in U, u.toFun x * (fderiv ℝ φ x) (Pi.single i 1)) +
          ∫ x in U, v.toFun x * (fderiv ℝ φ x) (Pi.single i 1) := by
      simp only [add_mul]
      exact integral_add (u.memL2.integrable_mul hd) (v.memL2.integrable_mul hd)
    have e2 : ∫ x in U, (u.grad x + v.grad x) i * φ x =
        (∫ x in U, u.grad x i * φ x) + ∫ x in U, v.grad x i * φ x := by
      simp only [Pi.add_apply, add_mul]
      exact integral_add ((u.gradMemL2 i).integrable_mul hφ2) ((v.gradMemL2 i).integrable_mul hφ2)
    rw [e1, e2, h1, h2, neg_add]

/-- A multiple of a function of `H¹`. -/
@[expose] def smul {U : Set (Vec d)} (c : ℝ) (u : H1Function U) : H1Function U where
  toFun x := c * u.toFun x
  grad x := c • u.grad x
  memL2 := u.memL2.const_mul c
  gradMemL2 i := (u.gradMemL2 i).const_mul c
  hasWeakGradient i φ hφ hc hs := by
    have h := u.hasWeakGradient i φ hφ hc hs
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [h, mul_neg]

theorem isTrace_add {O : Box d} (hO : O.IsNondegenerate) {u v : H1Function O.toSet}
    {g h : Vec d → ℝ} (hu : IsTrace O u g) (hv : IsTrace O v h) :
    IsTrace O (add u v) fun x => g x + h x := by
  refine ⟨hu.memL2.add hv.memL2, fun Φ hΦ => ?_⟩
  have hn := memLp_normalComponent O hO hΦ.continuous
  have e1 : ∫ x in O.toSet, ((add u v).toFun x * divergence Φ x +
        vecDot ((add u v).grad x) (Φ x)) =
      (∫ x in O.toSet, (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x))) +
        ∫ x in O.toSet, (v.toFun x * divergence Φ x + vecDot (v.grad x) (Φ x)) := by
    rw [← integral_add (integrable_green O u hΦ) (integrable_green O v hΦ)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [add, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have e2 : ∫ x, (g x + h x) * vecDot (Φ x) (O.outerNormal x) ∂O.surface =
      (∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface) +
        ∫ x, h x * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
    simp only [add_mul]
    exact integral_add (hu.memL2.integrable_mul hn) (hv.memL2.integrable_mul hn)
  rw [e1, e2, hu.green Φ hΦ, hv.green Φ hΦ]

theorem isTrace_smul {O : Box d} (c : ℝ) {u : H1Function O.toSet} {g : Vec d → ℝ}
    (hu : IsTrace O u g) : IsTrace O (smul c u) fun x => c * g x := by
  refine ⟨hu.memL2.const_mul c, fun Φ hΦ => ?_⟩
  have e1 : ∫ x in O.toSet, ((smul c u).toFun x * divergence Φ x +
        vecDot ((smul c u).grad x) (Φ x)) =
      c * ∫ x in O.toSet, (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul, vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]
  rw [e1, hu.green Φ hΦ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mul_assoc]

/-- The constant function on a box. -/
@[expose] def const (O : Box d) (c : ℝ) : H1Function O.toSet where
  toFun _ := c
  grad _ := 0
  memL2 := memLp_box O continuous_const
  gradMemL2 _ := memLp_box O continuous_const
  hasWeakGradient i φ hφ hc hs := by
    have h1 : Integrable (fun x => (fderiv ℝ φ x) (Pi.single i 1)) volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ _)
    have h0 : ∫ x, (fderiv ℝ φ x) (Pi.single i 1) = 0 := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun _ : Vec d => (1 : ℝ)) (g := φ) (v := Pi.single i 1)
        (by simp) (by simpa using h1)
        (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
        (fun _ _ => differentiableAt_const _) (fun x _ => (hφ.differentiable (by simp)) x)
      simpa using h
    have h2 : ∫ x in O.toSet, (fderiv ℝ φ x) (Pi.single i 1) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h0]
      intro x hx
      have : x ∉ tsupport φ := fun h => hx (hs h)
      rw [fderiv_of_notMem_tsupport ℝ this]
      rfl
    simp [integral_const_mul, h2]

theorem isTrace_const (O : Box d) (hO : O.IsNondegenerate) (c : ℝ) :
    IsTrace O (const O c) fun _ => c :=
  isTrace_of_continuousOn hO (const O c) continuousOn_const
    (fun _ _ => differentiableAt_const c) (fun x _ i => by simp [const])

/-! ## The energy product -/

theorem integrable_vecNormSq {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) :
    Integrable (fun x => vecNormSq (F x)) (volume.restrict U) := by
  refine (integrable_finsetSum Finset.univ fun i _ =>
    (hF i).integrable_mul (hF i)).congr (ae_of_all _ fun x => ?_)
  simp only [vecNormSq, vecDot, Pi.mul_apply]

theorem integrable_flux {U : Set (Vec d)} {a : CoeffField d} (ha : IsEllipticOn U a)
    {F G : Vec d → Vec d} (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U))
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    Integrable (fun x => vecDot (F x) (matVecMul (a x) (G x))) (volume.restrict U) := by
  obtain ⟨hm, lam, Lam, hell⟩ := ha
  refine integrable_finsetSum _ fun i _ => ?_
  simp only [matVecMul, Finset.mul_sum]
  refine integrable_finsetSum _ fun j _ => ?_
  have h : Integrable (fun x => a x i j * (F x i * G x j)) (volume.restrict U) := by
    refine ((hF i).integrable_mul (hG j)).bdd_mul (c := Lam) (hm i j) ?_
    filter_upwards [hell] with x hx
    exact hx.abs_entry_le i j
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  ring

/-! ## Forward extensions -/

variable {X : Type*} [Fintype X] {O : Box d} {𝒦 : ContactSystem d X} {a : CoeffField d}

/-- The boundary term of the weak equation is integrable. -/
theorem integrable_patch {K : Set (Vec d)} {g h : Vec d → ℝ} (hg : MemLp g 2 O.surface)
    (hh : MemLp h 2 O.surface) (c : ℝ) :
    Integrable (fun y => h y * (c - g y)) (O.surface.restrict K) :=
  (hh.restrict K).integrable_mul (((memLp_const c).sub hg).restrict K)

theorem isForwardExtension_add (hO : O.IsNondegenerate) (ha : IsEllipticOn O.toSet a)
    {f₁ f₂ : X → ℝ} {u₁ u₂ : H1Function O.toSet} {g₁ g₂ : Vec d → ℝ}
    (h₁ : IsForwardExtension O 𝒦 a f₁ u₁ g₁) (h₂ : IsForwardExtension O 𝒦 a f₂ u₂ g₂) :
    IsForwardExtension O 𝒦 a (fun x => f₁ x + f₂ x) (add u₁ u₂) fun x => g₁ x + g₂ x := by
  refine ⟨isTrace_add hO h₁.trace h₂.trace, fun v h hv => ?_⟩
  have e1 : ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) ((add u₁ u₂).grad x)) =
      (∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (u₁.grad x))) +
        ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (u₂.grad x)) := by
    rw [← integral_add (integrable_flux ha v.gradMemL2 u₁.gradMemL2)
      (integrable_flux ha v.gradMemL2 u₂.gradMemL2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [add, vecDot, matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [e1, h₁.weak v h hv, h₂.weak v h hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add, ← integral_add (integrable_patch h₁.trace.memL2 hv.memL2 _)
    (integrable_patch h₂.trace.memL2 hv.memL2 _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

theorem isForwardExtension_smul (c : ℝ) {f : X → ℝ} {u : H1Function O.toSet}
    {g : Vec d → ℝ} (h₁ : IsForwardExtension O 𝒦 a f u g) :
    IsForwardExtension O 𝒦 a (fun x => c * f x) (smul c u) fun x => c * g x := by
  refine ⟨isTrace_smul c h₁.trace, fun v h hv => ?_⟩
  have e1 : ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) ((smul c u).grad x)) =
      c * ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a x) (u.grad x)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul, vecDot, matVecMul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      ← Finset.mul_sum]
  rw [e1, h₁.weak v h hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- The constant voltage `c` has the forward extension `c`. -/
theorem isForwardExtension_const (hO : O.IsNondegenerate) (c : ℝ) :
    IsForwardExtension O 𝒦 a (fun _ => c) (const O c) fun _ => c :=
  ⟨isTrace_const O hO c, fun v h _ => by simp [const, vecDot, matVecMul]⟩

end HDHC.C3
