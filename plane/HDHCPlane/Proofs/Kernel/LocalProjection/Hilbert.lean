import HDHCPlane.Proofs.Kernel.LocalProjection.Caccioppoli
import Homogenization.Sobolev.Foundations.PoincareZeroTrace
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The Hilbert space of the local solutions

Helper of `LocalProjection.Stmt`. The space `H¹(U)` is a closed subspace of `L²(U; ℝ³)` (value and
gradient), `H¹₀(U)` the closure of the graphs of test functions. The bilinear form of a sample is
bounded, and coercive on `H¹₀`, so that a function with small residual is close to a solution
(Lax-Milgram). The pairings of the entries of the field with a fixed integrable function are
measurable for the σ-field of `U`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace HDHC.Plane.P9

variable (U : Set (Vec 2))

/-- `L²(U; ℝ³)`: the component `0` is a function, the components `1, 2` its gradient. -/
abbrev Triple : Type := Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict U)

/-- A component of a triple. -/
noncomputable def comp (j : Fin 3) : Triple U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 (volume.restrict U)

variable {U}

theorem coeFn_comp (j : Fin 3) (h : Triple U) :
    comp U j h =ᵐ[volume.restrict U] fun x => h x j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp h

theorem real_norm_sq {μ : Measure (Vec 2)} (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem real_inner_eq {μ : Measure (Vec 2)} (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [real_inner_comm]
  simp

theorem norm_sq_triple (h : Triple U) : ‖h‖ ^ 2 = ∑ j, ‖comp U j h‖ ^ 2 := by
  have hi : ∀ j, Integrable (fun x => comp U j h x ^ 2) (volume.restrict U) := fun j =>
    (Lp.memLp (comp U j h)).integrable_sq
  simp only [real_norm_sq]
  rw [← integral_finsetSum _ fun j _ => hi j, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun j => coeFn_comp j h] with x hx
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx j, Real.norm_eq_abs, sq_abs]

theorem norm_comp_le (j : Fin 3) (h : Triple U) : ‖comp U j h‖ ≤ ‖h‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_triple]
  exact Finset.single_le_sum (f := fun j => ‖comp U j h‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- The triple with one nonzero component `g`, in the slot `k`. -/
noncomputable def inSlot (k : Fin 3) (g : Lp ℝ 2 (volume.restrict U)) : Triple U :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLp g

/-- The triple with the three given components. -/
noncomputable def mkTriple (f : Fin 3 → Lp ℝ 2 (volume.restrict U)) : Triple U :=
  ∑ k : Fin 3, inSlot k (f k)

theorem comp_mkTriple (f : Fin 3 → Lp ℝ 2 (volume.restrict U)) (j : Fin 3) :
    comp U j (mkTriple f) = f j := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ x ∂volume.restrict U, ∀ k : Fin 3,
      inSlot k (f k) x = f k x • EuclideanSpace.single k (1 : ℝ) := by
    refine ae_all_iff.2 fun k => ?_
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ))).coeFn_compLp (f k)
  have h2 : ∀ᵐ x ∂volume.restrict U, mkTriple f x =
      ∑ k, f k x • EuclideanSpace.single k (1 : ℝ) := by
    unfold mkTriple
    simp only [Fin.sum_univ_three]
    filter_upwards [h1, Lp.coeFn_add (inSlot 0 (f 0) + inSlot 1 (f 1)) (inSlot 2 (f 2)),
      Lp.coeFn_add (inSlot 0 (f 0)) (inSlot 1 (f 1))] with x hx h3 h4
    rw [h3, Pi.add_apply, h4, Pi.add_apply, hx 0, hx 1, hx 2]
  filter_upwards [coeFn_comp j (mkTriple f), h2] with x h3 h4
  rw [h3, h4]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-! ## `H¹` and `H¹₀` -/

/-- The integral of a component against a fixed square integrable function. -/
theorem continuous_integral_comp (j : Fin 3) {ψ : Vec 2 → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict U)) :
    Continuous fun h : Triple U => ∫ x in U, comp U j h x * ψ x := by
  have e : (fun h : Triple U => ∫ x in U, comp U j h x * ψ x) =
      fun h => ⟪comp U j h, hψ.toLp ψ⟫ := by
    funext h
    rw [real_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with x hx
    rw [hx]
  rw [e]
  exact (comp U j).continuous.inner continuous_const

theorem integrable_comp_mul (j : Fin 3) (h : Triple U) {ψ : Vec 2 → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict U)) :
    Integrable (fun x => comp U j h x * ψ x) (volume.restrict U) :=
  (Lp.memLp (comp U j h)).integrable_mul hψ

theorem memLp_test {φ : Vec 2 → ℝ} (hφ : IsLocalTest U φ) :
    MemLp φ 2 (volume.restrict U) :=
  (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport).restrict U

theorem memLp_dtest {φ : Vec 2 → ℝ} (hφ : IsLocalTest U φ) (i : Fin 2) :
    MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) 2 (volume.restrict U) :=
  (((hφ.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
      (hφ.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1))).restrict U

variable (U) in
/-- `H¹(U)`: the second and third components are the weak gradient of the first. -/
noncomputable def sobolev : Submodule ℝ (Triple U) where
  carrier := {h | ∀ (i : Fin 2) (φ : Vec 2 → ℝ), IsLocalTest U φ →
    ∫ x in U, comp U 0 h x * fderiv ℝ φ x (Pi.single i 1) =
      -∫ x in U, comp U i.succ h x * φ x}
  zero_mem' := by
    intro i φ _
    have h0 : ∀ j : Fin 3, ∀ ψ : Vec 2 → ℝ, ∫ x in U, comp U j 0 x * ψ x = 0 := by
      intro j ψ
      refine integral_eq_zero_of_ae ?_
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [h0, h0, neg_zero]
  add_mem' := by
    intro f g hf hg i φ hφ
    have add : ∀ j : Fin 3, ∀ ψ : Vec 2 → ℝ, MemLp ψ 2 (volume.restrict U) →
        ∫ x in U, comp U j (f + g) x * ψ x =
          (∫ x in U, comp U j f x * ψ x) + ∫ x in U, comp U j g x * ψ x := by
      intro j ψ hψ
      rw [← integral_add (integrable_comp_mul j f hψ) (integrable_comp_mul j g hψ), map_add]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (comp U j f) (comp U j g)] with x hx
      rw [hx, Pi.add_apply, add_mul]
    rw [add 0 _ (memLp_dtest hφ i), add i.succ _ (memLp_test hφ), hf i φ hφ, hg i φ hφ, neg_add]
  smul_mem' := by
    intro c f hf i φ hφ
    have smul : ∀ j : Fin 3, ∀ ψ : Vec 2 → ℝ,
        ∫ x in U, comp U j (c • f) x * ψ x = c * ∫ x in U, comp U j f x * ψ x := by
      intro j ψ
      rw [← integral_const_mul, map_smul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (comp U j f)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [smul, smul, hf i φ hφ, mul_neg]

theorem isClosed_sobolev : IsClosed (sobolev U : Set (Triple U)) := by
  have e : (sobolev U : Set (Triple U)) = ⋂ (i : Fin 2) (φ : Vec 2 → ℝ)
      (_ : IsLocalTest U φ), {h | ∫ x in U, comp U 0 h x * fderiv ℝ φ x (Pi.single i 1) =
        -∫ x in U, comp U i.succ h x * φ x} := by
    ext h
    simp only [mem_iInter]
    rfl
  rw [e]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun hφ => ?_
  exact isClosed_eq (continuous_integral_comp 0 (memLp_dtest hφ i))
    (continuous_integral_comp i.succ (memLp_test hφ)).neg

/-- An element of `H¹(U)` as a function with a weak gradient. -/
noncomputable def toH1Fun {h : Triple U} (hh : h ∈ sobolev U) : H1Function U where
  toFun x := comp U 0 h x
  grad x i := comp U i.succ h x
  memL2 := Lp.memLp _
  gradMemL2 _ := Lp.memLp _
  hasWeakGradient i φ hφ hc hs := hh i φ ⟨hφ, hc, hs⟩

/-- The components of a function of `H¹(U)`. -/
noncomputable def compsOf (w : H1Function U) : Fin 3 → Lp ℝ 2 (volume.restrict U) :=
  Fin.cons (w.memL2.toLp _) fun i => (w.gradMemL2 i).toLp _

/-- A function of `H¹(U)` as a triple. -/
noncomputable def ofH1 (w : H1Function U) : Triple U := mkTriple (compsOf w)

theorem comp_ofH1_zero (w : H1Function U) :
    comp U 0 (ofH1 w) =ᵐ[volume.restrict U] w.toFun := by
  rw [ofH1, comp_mkTriple]
  exact w.memL2.coeFn_toLp

theorem comp_ofH1_succ (w : H1Function U) (i : Fin 2) :
    comp U i.succ (ofH1 w) =ᵐ[volume.restrict U] fun x => w.grad x i := by
  rw [ofH1, comp_mkTriple, compsOf, Fin.cons_succ]
  exact (w.gradMemL2 i).coeFn_toLp

theorem ofH1_mem (w : H1Function U) : ofH1 w ∈ sobolev U := by
  intro i φ hφ
  have e1 : ∫ x in U, comp U 0 (ofH1 w) x * fderiv ℝ φ x (Pi.single i 1) =
      ∫ x in U, w.toFun x * fderiv ℝ φ x (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [comp_ofH1_zero w] with x hx
    rw [hx]
  have e2 : ∫ x in U, comp U i.succ (ofH1 w) x * φ x = ∫ x in U, w.grad x i * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [comp_ofH1_succ w i] with x hx
    rw [hx]
  rw [e1, e2]
  exact w.hasWeakGradient i φ hφ.contDiff hφ.hasCompactSupport hφ.tsupport_subset

variable (U) in
/-- The graphs of the test functions. -/
noncomputable def testGraphs : Submodule ℝ (Triple U) where
  carrier := {h | ∃ φ : Vec 2 → ℝ, IsLocalTest U φ ∧
    comp U 0 h =ᵐ[volume.restrict U] φ ∧
    ∀ i : Fin 2, comp U i.succ h =ᵐ[volume.restrict U] fun x => fderiv ℝ φ x (Pi.single i 1)}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩, ?_, fun i => ?_⟩
    · rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict U)
    · rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx
      rw [hx, Pi.zero_apply, fderiv_zero, Pi.zero_apply, zero_apply]
  add_mem' := by
    rintro f g ⟨φ, hφ, hf0, hf⟩ ⟨ψ, hψ, hg0, hg⟩
    refine ⟨φ + ψ, ⟨hφ.contDiff.add hψ.contDiff, hφ.hasCompactSupport.add hψ.hasCompactSupport,
      (tsupport_add φ ψ).trans (union_subset hφ.tsupport_subset hψ.tsupport_subset)⟩, ?_,
      fun i => ?_⟩
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (comp U 0 f) (comp U 0 g), hf0, hg0] with x h1 h2 h3
      rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (comp U i.succ f) (comp U i.succ g), hf i, hg i]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, fderiv_add (hφ.contDiff.differentiable (by simp) x)
        (hψ.contDiff.differentiable (by simp) x), add_apply]
  smul_mem' := by
    rintro c f ⟨φ, hφ, hf0, hf⟩
    refine ⟨fun x => c * φ x, ⟨contDiff_const.mul hφ.contDiff, hφ.hasCompactSupport.mul_left,
      (tsupport_mul_subset_right).trans hφ.tsupport_subset⟩, ?_, fun i => ?_⟩
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (comp U 0 f), hf0] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (comp U i.succ f), hf i] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul,
        fderiv_const_mul (hφ.contDiff.differentiable (by simp) x), smul_apply, smul_eq_mul]

variable (U) in
/-- `H¹₀(U)`, the closure of the graphs of the test functions. -/
noncomputable def sobolevZero : Submodule ℝ (Triple U) := (testGraphs U).topologicalClosure

theorem sobolevZero_le : sobolevZero U ≤ sobolev U := by
  refine Submodule.topologicalClosure_minimal _ ?_ isClosed_sobolev
  rintro h ⟨φ, hφ, h0, h1⟩ i ψ hψ
  have e1 : ∫ x in U, comp U 0 h x * fderiv ℝ ψ x (Pi.single i 1) =
      ∫ x in U, φ x * fderiv ℝ ψ x (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    rw [hx]
  have e2 : ∫ x in U, comp U i.succ h x * ψ x =
      ∫ x in U, fderiv ℝ φ x (Pi.single i 1) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [h1 i] with x hx
    rw [hx]
  rw [e1, e2]
  exact Homogenization.HasWeakPartialDerivOn.of_contDiff (hφ.contDiff.of_le (by simp)) ψ
    hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset

/-- A test function as an element of `H¹₀(U)` of the library. -/
noncomputable def h10Test {φ : Vec 2 → ℝ} (hφ : IsLocalTest U φ) :
    Homogenization.H10Function U where
  toFun := φ
  grad x i := fderiv ℝ φ x (Pi.single i 1)
  memL2 := memLp_test hφ
  gradMemL2 i := memLp_dtest hφ i
  hasWeakGradient _ :=
    Homogenization.HasWeakPartialDerivOn.of_contDiff (hφ.contDiff.of_le (by simp))
  approx _ := φ
  approx_smooth _ := hφ.contDiff
  approx_hasCompactSupport _ := hφ.hasCompactSupport
  approx_support_subset _ := hφ.tsupport_subset
  tendsto_approx := by
    have h : (fun x => φ x - φ x) = (0 : Vec 2 → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds
  tendsto_approx_grad i := by
    have h : (fun x => (fderiv ℝ φ x) (Homogenization.basisVec i) -
        (fderiv ℝ φ x) (Pi.single i 1)) = (0 : Vec 2 → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds

/-- The Poincaré inequality on `H¹₀(U)`. -/
theorem exists_poincare (hU : Homogenization.IsOpenBoundedConvexDomain U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ sobolevZero U,
      ‖comp U 0 v‖ ≤ C * (‖comp U 1 v‖ + ‖comp U 2 v‖) := by
  obtain ⟨C, hC, hP⟩ :=
    Homogenization.H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hU
  refine ⟨C, hC, fun v hv => ?_⟩
  have hcl : IsClosed {v : Triple U | ‖comp U 0 v‖ ≤ C * (‖comp U 1 v‖ + ‖comp U 2 v‖)} :=
    isClosed_le (comp U 0).continuous.norm
      (continuous_const.mul ((comp U 1).continuous.norm.add (comp U 2).continuous.norm))
  refine closure_minimal (s := (testGraphs U : Set (Triple U))) ?_ hcl hv
  rintro h ⟨φ, hφ, h0, h1⟩
  have key := hP (h10Test hφ)
  have e0 : ‖(h10Test hφ).toH1Function.toScalarL2‖ = ‖comp U 0 h‖ := by
    rw [Homogenization.H1Function.toScalarL2, Homogenization.toScalarL2, Lp.norm_toLp,
      Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae h0.symm
  have e1 : (h10Test hφ).toH1Function.gradientCoordL2NormSum =
      ‖comp U 1 h‖ + ‖comp U 2 h‖ := by
    have e2 : ∀ i : Fin 2, ‖(h10Test hφ).toH1Function.gradCoordToScalarL2 i‖ =
        ‖comp U i.succ h‖ := by
      intro i
      rw [Homogenization.H1Function.gradCoordToScalarL2, Homogenization.toScalarL2,
        Lp.norm_toLp, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae (h1 i).symm
    rw [Homogenization.H1Function.gradientCoordL2NormSum, Fin.sum_univ_two, e2, e2]
    rfl
  rw [e0, e1] at key
  exact key

/-! ## The form of a sample -/

/-- An entry of the field as an element of `L^∞(U)`. -/
noncomputable def entry (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U) (a : CoeffSpace 2)
    (i j : Fin 2) : Lp ℝ ∞ (volume.restrict U) :=
  (memLp_top_entry a hUb hUm i j).toLp _

variable (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U) (a : CoeffSpace 2)

/-- `B_a(h, v) = ∫_U 𝐚 ∇h · ∇v`. -/
noncomputable def form : Triple U →L[ℝ] Triple U →L[ℝ] ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (innerSL ℝ).bilinearComp
    (((ContinuousLinearMap.lsmul ℝ ℝ).holderL (volume.restrict U) ∞ 2 2
      (entry hUb hUm a i j)).comp (comp U j.succ)) (comp U i.succ)

theorem form_apply (h v : Triple U) : form hUb hUm a h v = ∑ i : Fin 2, ∑ j : Fin 2,
    ∫ x in U, a.field x i j * (comp U j.succ h x * comp U i.succ v x) := by
  simp only [form, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (entry hUb hUm a i j)
    (comp U j.succ h), (memLp_top_entry a hUb hUm i j).coeFn_toLp] with x h1 h2
  rw [ContinuousLinearMap.holderL_apply_apply, h1]
  rw [show entry hUb hUm a i j x = a.field x i j from h2, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, mul_assoc]

/-- `B_a(h, v)` is the integral of `𝐚 g · g'` for any representatives of the gradients. -/
theorem form_eq_integral (h v : Triple U) {g g' : Vec 2 → Vec 2}
    (hg : ∀ i : Fin 2, comp U i.succ h =ᵐ[volume.restrict U] fun x => g x i)
    (hg' : ∀ i : Fin 2, comp U i.succ v =ᵐ[volume.restrict U] fun x => g' x i) :
    form hUb hUm a h v = ∫ x in U, vecDot (matVecMul (a.field x) (g x)) (g' x) := by
  have hint : ∀ i j : Fin 2, Integrable
      (fun x => a.field x i j * (comp U j.succ h x * comp U i.succ v x))
      (volume.restrict U) := by
    intro i j
    have h1 := (Lp.memLp (comp U j.succ h)).integrable_mul (Lp.memLp (comp U i.succ v))
    exact h1.mul_of_top_right (memLp_top_entry a hUb hUm i j)
  rw [form_apply]
  simp only [← integral_finsetSum _ fun j (_ : j ∈ Finset.univ) => hint _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hg, ae_all_iff.2 hg'] with x h1 h2
  simp only [vecDot, matVecMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h1 j, h2 i]
  ring

/-- The form is coercive on `H¹₀(U)`. -/
theorem exists_coercive (hU : Homogenization.IsOpenBoundedConvexDomain U) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ sobolevZero U, c * ‖v‖ ^ 2 ≤ form hUb hUm a v v := by
  obtain ⟨C, hC, hP⟩ := exists_poincare hU
  obtain ⟨R, hR⟩ := hUb.subset_ball (0 : Vec 2)
  obtain ⟨lam, Lam, hlam, -, hell⟩ := a.2 (max R 1) (lt_max_of_lt_right one_pos)
  have hellU : ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix lam Lam (a.field x) := by
    filter_upwards [ae_restrict_of_ae hell, ae_restrict_mem hUm] with x hx hxU
    exact hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxU))
  refine ⟨lam / (4 * C ^ 2 + 1), by positivity, fun v hv => ?_⟩
  set g : Vec 2 → Vec 2 := fun x i => comp U i.succ v x with hg
  have hgm : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => Lp.memLp _
  have hflux : MemLp (fun x => matVecMul (a.field x) (g x)) 2 (volume.restrict U) :=
    MemLp.of_eval fun i => memLp_flux a hUb hUm hgm i
  have hN : Integrable (fun x => vecNormSq (g x)) (volume.restrict U) :=
    P2.integrable_vecDot_of_memLp (MemLp.of_eval hgm) (MemLp.of_eval hgm)
  have h1 : lam * ∫ x in U, vecNormSq (g x) ≤ form hUb hUm a v v := by
    rw [form_eq_integral hUb hUm a v v (g := g) (g' := g) (fun _ => EventuallyEq.rfl)
      fun _ => EventuallyEq.rfl, ← integral_const_mul]
    refine integral_mono_ae (hN.const_mul _)
      (P2.integrable_vecDot_of_memLp hflux (MemLp.of_eval hgm)) ?_
    filter_upwards [hellU] with x hx
    refine (hx.2.2.1 (g x)).trans (le_of_eq ?_)
    simp only [vecDot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∫ x in U, vecNormSq (g x) = ‖comp U 1 v‖ ^ 2 + ‖comp U 2 v‖ ^ 2 := by
    have e : (fun x => vecNormSq (g x)) = fun x => comp U 1 v x ^ 2 + comp U 2 v x ^ 2 := by
      funext x
      simp [hg, vecNormSq, vecDot, Fin.sum_univ_two, sq]
    rw [e, integral_add (Lp.memLp (comp U 1 v)).integrable_sq
      (Lp.memLp (comp U 2 v)).integrable_sq, real_norm_sq, real_norm_sq]
  have h3 : ‖v‖ ^ 2 ≤ (4 * C ^ 2 + 1) * (‖comp U 1 v‖ ^ 2 + ‖comp U 2 v‖ ^ 2) := by
    rw [norm_sq_triple, Fin.sum_univ_three]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hP v hv) 2
    rw [mul_pow] at h4
    have h5 : (‖comp U 1 v‖ + ‖comp U 2 v‖) ^ 2 ≤
        2 * (‖comp U 1 v‖ ^ 2 + ‖comp U 2 v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖comp U 1 v‖ - ‖comp U 2 v‖)]
    have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg C))
    have h7 : 0 ≤ C ^ 2 * (‖comp U 1 v‖ ^ 2 + ‖comp U 2 v‖ ^ 2) := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h8 := mul_le_mul_of_nonneg_left h3 hlam.le
  rw [h2] at h1
  have h9 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * C ^ 2 + 1 by positivity)
  nlinarith

/-- The solutions in `H¹(U)`. -/
noncomputable def solutions : Set (Triple U) :=
  {h | h ∈ sobolev U ∧ ∀ v ∈ sobolevZero U, form hUb hUm a h v = 0}

/-- **Lax-Milgram.** A function of `H¹(U)` with a small residual is close to a solution. -/
theorem exists_near_solution {c : ℝ} (hc : 0 < c)
    (hco : ∀ v ∈ sobolevZero U, c * ‖v‖ ^ 2 ≤ form hUb hUm a v v) {h : Triple U}
    (hh : h ∈ sobolev U) {ε : ℝ} (hε : 0 ≤ ε)
    (hres : ∀ v ∈ sobolevZero U, |form hUb hUm a h v| ≤ ε * ‖v‖) :
    ∃ s ∈ solutions hUb hUm a, ‖h - s‖ ≤ ε / c := by
  have : CompleteSpace (sobolevZero U) :=
    (testGraphs U).isClosed_topologicalClosure.completeSpace_coe
  set Z := sobolevZero U with hZ
  set B₀ : Z →L[ℝ] Z →L[ℝ] ℝ := (form hUb hUm a).bilinearComp Z.subtypeL Z.subtypeL with hB₀
  have hB : IsCoercive B₀ := by
    refine ⟨c, hc, fun v => ?_⟩
    have := hco v v.2
    rw [sq, ← mul_assoc] at this
    exact this
  set e := hB.continuousLinearEquivOfBilin with he
  set ℓ : StrongDual ℝ Z := (form hUb hUm a h).comp Z.subtypeL with hℓ
  set z : Z := e.symm ((InnerProductSpace.toDual ℝ Z).symm ℓ) with hz
  have hsol : ∀ v : Z, form hUb hUm a z v = form hUb hUm a h v := by
    intro v
    have h1 := hB.continuousLinearEquivOfBilin_apply z v
    rw [← he, hz, e.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at h1
    exact h1.symm
  refine ⟨h - z, ⟨(sobolev U).sub_mem hh (sobolevZero_le z.2), fun v hv => ?_⟩, ?_⟩
  · rw [map_sub, sub_apply, hsol ⟨v, hv⟩, sub_self]
  rw [sub_sub_cancel, le_div_iff₀ hc]
  rcases (norm_nonneg (z : Triple U)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact hε
  have h1 := hco z z.2
  rw [hsol z] at h1
  have h2 := h1.trans ((le_abs_self _).trans (hres z z.2))
  refine le_of_mul_le_mul_right ?_ h0
  nlinarith

/-! ## Measurability -/

theorem measurable_coeffPairing_coeffSigma (e e' : Vec 2) {φ : Vec 2 → ℝ} (hφ : IsLocalTest U φ) :
    Measurable[coeffSigma 2 U] (coeffPairing e e' φ) := fun t ht =>
  MeasurableSpace.measurableSet_generateFrom ⟨e, e', φ, hφ, t, ht, rfl⟩

theorem coeffPairing_single (i j : Fin 2) {φ : Vec 2 → ℝ} (hφ : IsLocalTest U φ)
    (a : CoeffSpace 2) :
    coeffPairing (Pi.single j 1) (Pi.single i 1) φ a = ∫ x in U, a.field x i j * φ x := by
  have e : (fun x => vecDot (Pi.single i 1) (matVecMul (a.field x) (Pi.single j 1)) * φ x) =
      fun x => a.field x i j * φ x := by
    funext x
    simp [vecDot, matVecMul, Pi.single_apply]
  rw [coeffPairing, e]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h), mul_zero]

/-- If the pairing with `f_n` is measurable and `f_n → f` in `L¹(U)`, so is that with `f`. -/
theorem measurable_pairing_of_tendsto [IsFiniteMeasure (volume.restrict U)]
    (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U) (i j : Fin 2) {f : Vec 2 → ℝ}
    {F : ℕ → Vec 2 → ℝ} (hf : Integrable f (volume.restrict U))
    (hF : ∀ n, Integrable (F n) (volume.restrict U))
    (hm : ∀ n, Measurable[coeffSigma 2 U] fun a : CoeffSpace 2 =>
      ∫ x in U, a.field x i j * F n x)
    (hlim : Tendsto (fun n => ∫ x in U, ‖F n x - f x‖) atTop (𝓝 0)) :
    Measurable[coeffSigma 2 U] fun a : CoeffSpace 2 => ∫ x in U, a.field x i j * f x := by
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 U
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun a => ?_)
  obtain ⟨R, hR⟩ := hUb.subset_ball (0 : Vec 2)
  obtain ⟨lam, Lam, -, -, hell⟩ := a.2 (max R 1) (lt_max_of_lt_right one_pos)
  have hbd : ∀ᵐ x ∂volume.restrict U, ‖a.field x i j‖ ≤ Lam := by
    filter_upwards [ae_restrict_of_ae hell, ae_restrict_mem hUm] with x hx hxU
    exact IsEllipticMatrix.abs_entry_le
      (hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxU))) i j
  have ha := (memLp_top_entry a hUb hUm i j).aestronglyMeasurable
  have hI : ∀ g : Vec 2 → ℝ, Integrable g (volume.restrict U) →
      Integrable (fun x => a.field x i j * g x) (volume.restrict U) := fun g hg =>
    hg.bdd_mul ha hbd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := hlim.const_mul Lam
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  rw [← integral_sub (hI _ (hF n)) (hI _ hf), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hF n).sub hf).norm.const_mul Lam) ?_
  filter_upwards [hbd] with x hx
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The pairing of an entry of the field with an integrable function on an open cube is measurable
for the σ-field of the cube. -/
theorem measurable_pairing {Q : Cube 2} (i j : Fin 2) {f : Vec 2 → ℝ}
    (hf : Integrable f (volume.restrict Q.toSet)) :
    Measurable[coeffSigma 2 Q.toSet] fun a : CoeffSpace 2 =>
      ∫ x in Q.toSet, a.field x i j * f x := by
  have hfin : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact Q.isBounded.measure_lt_top⟩
  -- smooth functions of compact support, first cut off inside the cube
  have smooth : ∀ g : Vec 2 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Measurable[coeffSigma 2 Q.toSet] fun a : CoeffSpace 2 =>
        ∫ x in Q.toSet, a.field x i j * g x := by
    intro g hg hgc
    rcases le_or_gt Q.side 0 with h0 | hQ
    · have e : Q.toSet = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have := hx 0
        linarith [this.1, this.2]
      have e1 : (fun a : CoeffSpace 2 => ∫ x in Q.toSet, a.field x i j * g x) = fun _ => 0 := by
        funext a
        rw [e, Measure.restrict_empty, integral_zero_measure]
      rw [e1]
      exact measurable_const
    set θ : ℕ → ℝ := fun n => 1 - 1 / (n + 2) with hθ
    have hθ1 : ∀ n, θ n < 1 := fun n => sub_lt_self _ (by positivity)
    have hcut : ∀ n, ∃ ζ : Vec 2 → ℝ, IsLocalTest Q.toSet ζ ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
        ∀ x ∈ closedShrink Q (θ n), ζ x = 1 := by
      intro n
      have h12 : θ n < (θ n + 1) / 2 := by linarith [hθ1 n]
      have h2 : (θ n + 1) / 2 < 1 := by linarith [hθ1 n]
      set W : Cube 2 := ⟨Q.center, (θ n + 1) / 2 * Q.side⟩ with hW
      have hdisj : Disjoint W.toSetᶜ (closedShrink Q (θ n)) :=
        disjoint_compl_left_iff_subset.2 (closedShrink_subset hQ h12)
      obtain ⟨ζ, hζ, hrange, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
        W.isOpen.isClosed_compl (isCompact_closedShrink Q (θ n)).isClosed hdisj
      have hsupp : Function.support ζ ⊆ W.toSet := by
        intro x hx
        by_contra hcon
        exact hx ((h0 x).1 hcon)
      have htsupp : tsupport ζ ⊆ closedShrink Q ((θ n + 1) / 2) :=
        closure_minimal (hsupp.trans (toSet_shrink_subset Q _))
          (isCompact_closedShrink Q _).isClosed
      refine ⟨ζ, ⟨hζ, (isCompact_closedShrink Q _).of_isClosed_subset (isClosed_tsupport ζ)
        htsupp, htsupp.trans (closedShrink_subset_toSet hQ h2)⟩,
        fun x => hrange (mem_range_self x), fun x hx => (h1 x).1 hx⟩
    choose ζ hζ hrange hone using hcut
    have htest : ∀ n, IsLocalTest Q.toSet fun x => ζ n x * g x := fun n =>
      ⟨(hζ n).contDiff.mul hg, (hζ n).hasCompactSupport.mul_right,
        (tsupport_mul_subset_left).trans (hζ n).tsupport_subset⟩
    have hgi : Integrable g (volume.restrict Q.toSet) :=
      (hg.continuous.integrable_of_hasCompactSupport hgc).restrict
    refine measurable_pairing_of_tendsto Q.isBounded Q.measurableSet i j
      (F := fun n x => ζ n x * g x) hgi (fun n => (memLp_test (htest n)).integrable one_le_two)
      (fun n => ?_) ?_
    · have h := measurable_coeffPairing_coeffSigma (Pi.single j 1) (Pi.single i 1) (htest n)
      have e : coeffPairing (Pi.single j 1) (Pi.single i 1) (fun x => ζ n x * g x) =
          fun a => ∫ x in Q.toSet, a.field x i j * (ζ n x * g x) :=
        funext fun a => coeffPairing_single i j (htest n) a
      rw [e] at h
      exact h
    have lim : Tendsto (fun n => ∫ x in Q.toSet, ‖ζ n x * g x - g x‖) atTop
        (𝓝 (∫ _ in Q.toSet, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) (fun n => ?_)
        hgi.norm (fun n => ae_of_all _ fun x => ?_) ?_
      · exact (((hζ n).contDiff.continuous.mul hg.continuous).sub
          hg.continuous).norm.aestronglyMeasurable
      · rw [norm_norm]
        have h1 := hrange n x
        have e : ζ n x * g x - g x = (ζ n x - 1) * g x := by ring
        rw [e, norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
      have hx' : ({x} : Set (Vec 2)) ⊆ Q.toSet := singleton_subset_iff.2 hx
      obtain ⟨t, ht0, ht1, hxt⟩ := exists_subset_closedShrink hQ isCompact_singleton hx'
      have hev : ∀ᶠ n in atTop, ζ n x = 1 := by
        have h1 : Tendsto θ atTop (𝓝 1) := by
          have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          have h3 := h2.const_sub 1
          rw [sub_zero] at h3
          refine h3.congr fun n => ?_
          simp only [hθ, Function.comp, Nat.cast_add, Nat.cast_one]
          ring
        filter_upwards [h1.eventually_const_lt ht1] with n hn
        refine hone n x fun k _ => ?_
        have h4 := hxt (mem_singleton x) k (mem_univ k)
        have h5 := mul_lt_mul_of_pos_right hn hQ
        constructor <;> linarith [h4.1, h4.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      rw [hn, one_mul, sub_self, norm_zero]
    rwa [integral_zero] at lim
  have hf1 : MemLp f 1 (volume.restrict Q.toSet) := memLp_one_iff_integrable.2 hf
  have happ : ∀ n : ℕ, ∃ g : Vec 2 → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (f - g) 1 (volume.restrict Q.toSet) ≤ ENNReal.ofReal (1 / (n + 1)) := fun n =>
    hf1.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl Nat.one_div_pos_of_nat
  choose g hgc hg hgf using happ
  have hgi : ∀ n, Integrable (g n) (volume.restrict Q.toSet) := fun n =>
    ((hg n).continuous.integrable_of_hasCompactSupport (hgc n)).restrict
  refine measurable_pairing_of_tendsto Q.isBounded Q.measurableSet i j (F := g) hf hgi
    (fun n => smooth _ (hg n) (hgc n)) ?_
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 := hgf n
  have h3 : AEStronglyMeasurable (f - g n) (volume.restrict Q.toSet) :=
    hf.aestronglyMeasurable.sub (hgi n).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm h3] at h1
  have h2 : ∫ x in Q.toSet, ‖g n x - f x‖ = ∫ x in Q.toSet, ‖(f - g n) x‖ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Pi.sub_apply, norm_sub_rev]
  rw [h2, integral_norm_eq_lintegral_enorm h3]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

end HDHC.Plane.P9
