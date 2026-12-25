module

public import HDHC.Defs.Cell.Boundary
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Defs.Foundation
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Restriction of a function of `H¹`, and of a current

Helpers for (3.5)-(3.7): a function of `H¹` of a box restricts to every smaller set, and a current
that has a normal trace off a part of the boundary is divergence free in the box, so that it is a
compatible pair with a gradient on every smaller set.
-/

public section

open MeasureTheory Set Filter Topology

namespace HDHC.C6

variable {d : ℕ}

/-- The restriction of a function of `H¹(U)` to a subset `V`. -/
@[expose] def restrictH1 {U V : Set (Vec d)} (h : V ⊆ U) (u : H1Function U) : H1Function V where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2.mono_measure (Measure.restrict_mono h le_rfl)
  gradMemL2 i := (u.gradMemL2 i).mono_measure (Measure.restrict_mono h le_rfl)
  hasWeakGradient i φ hφ hc hs := by
    have h0 : ∀ x, x ∉ V → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hx' =>
      hx (hs hx')
    have h1 : ∀ x, x ∉ V → (fderiv ℝ φ x) (Pi.single i 1) = 0 := fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ fun hx' => hx (hs hx')]; rfl
    have key : ∀ f : Vec d → ℝ, (∀ x, x ∉ V → f x = 0) → ∫ x in U, f x = ∫ x in V, f x :=
      fun f hf => (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => hf x fun h' => hx (h h')).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm
    have e := u.hasWeakGradient i φ hφ hc (hs.trans h)
    rwa [key _ fun x hx => by rw [h1 x hx, mul_zero],
      key _ fun x hx => by rw [h0 x hx, mul_zero]] at e

theorem memLp_component {μ : Measure (Vec d)} {j : Vec d → Vec d} (hj : MemLp j 2 μ) (i : Fin d) :
    MemLp (fun x => j x i) 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp' hj

/-- Convergence in `L²` passes to the integrals against a function in `L²`. -/
theorem tendsto_integral_mul {μ : Measure (Vec d)} {f : ℕ → Vec d → ℝ} {g h : Vec d → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, h x * f n x ∂μ) atTop (𝓝 (∫ x, h x * g x ∂μ)) := by
  have e : ∀ (u : Vec d → ℝ) (hu : MemLp u 2 μ),
      ∫ x, h x * u x ∂μ = inner ℝ (hh.toLp h) (hu.toLp u) := by
    intro u hu
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 hlim
  rw [e g hg]
  refine (tendsto_const_nhds.inner h1).congr fun n => ?_
  exact (e _ (hf n)).symm

/-- A current with a normal trace off a part `Γ` of the boundary has, with the gradient of a
function of `H¹(O)`, a compatible pair on every open subset of `O`. -/
theorem compatible_of_normalTraceOff {O : Box d} (hO : O.IsNondegenerate) {Γ : Set (Vec d)}
    (hΓ : Γ ⊆ O.boundary) {j : Vec d → Vec d} {b : Vec d → ℝ} (hj : IsNormalTraceOff O Γ j b)
    (u : H1Function O.toSet) {U : Set (Vec d)} (hUO : U ⊆ O.toSet) :
    IsCompatiblePair U fun x => (u.grad x, j x) := by
  have hjU : MemLp j 2 (volume.restrict U) :=
    hj.field_memL2.mono_measure (Measure.restrict_mono hUO le_rfl)
  refine ⟨⟨restrictH1 hUO u, EventuallyEq.rfl⟩, hjU, fun v => ?_⟩
  have hsm : ∀ n i, MemLp (fun x => (fderiv ℝ (v.approx n) x) (Pi.single i 1)) 2
      (volume.restrict U) := by
    intro n i
    have hc : Continuous fun x => (fderiv ℝ (v.approx n) x) (Pi.single i 1) :=
      ((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport
      ((v.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict _
  have hzero : ∀ n, ∑ i, ∫ x in U, j x i * (fderiv ℝ (v.approx n) x) (Pi.single i 1) = 0 := by
    intro n
    have hs := v.approx_support_subset n
    have h0 : ∀ x, x ∉ U → v.approx n x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx')
    have h1 : ∀ x, x ∉ U → ∀ i, (fderiv ℝ (v.approx n) x) (Pi.single i 1) = 0 := fun x hx i => by
      rw [fderiv_of_notMem_tsupport ℝ fun hx' => hx (hs hx')]; rfl
    have h2 := hj.green (v.approx n) (v.approx_smooth n) fun x hx =>
      h0 x fun hxU => (hΓ hx).2 (hUO hxU)
    have h3 : ∫ x in Γᶜ, b x * v.approx n x ∂O.surface = 0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [Box.ae_surface_mem_boundary hO] with x hx
      rw [h0 x fun hxU => hx.2 (hUO hxU), mul_zero, Pi.zero_apply]
    rw [h3] at h2
    have h4 : ∫ x in O.toSet, vecDot (j x) (fun i => (fderiv ℝ (v.approx n) x) (Pi.single i 1)) =
        ∫ x in U, vecDot (j x) (fun i => (fderiv ℝ (v.approx n) x) (Pi.single i 1)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero O.measurableSet_toSet hUO
        fun x hx => ?_
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h1 x hx.2 i)
    rw [h4] at h2
    have hint : ∀ i ∈ Finset.univ, Integrable
        (fun x => j x i * (fderiv ℝ (v.approx n) x) (Pi.single i 1)) (volume.restrict U) :=
      fun i _ => (memLp_component hjU i).integrable_mul (hsm n i)
    rw [← integral_finsetSum _ hint]
    exact h2
  have hgr : ∀ i, MemLp (fun x => v.toH1Function.grad x i) 2 (volume.restrict U) :=
    v.toH1Function.gradMemL2
  have hlim : Tendsto (fun n => ∑ i, ∫ x in U, j x i * (fderiv ℝ (v.approx n) x) (Pi.single i 1))
      atTop (𝓝 (∑ i, ∫ x in U, j x i * v.toH1Function.grad x i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_integral_mul (fun n => hsm n i) (hgr i)
      (memLp_component hjU i) (v.tendsto_approx_grad i)
  simp only [hzero] at hlim
  have h := tendsto_nhds_unique hlim tendsto_const_nhds
  have hint : ∀ i ∈ Finset.univ, Integrable (fun x => j x i * v.toH1Function.grad x i)
      (volume.restrict U) := fun i _ => (memLp_component hjU i).integrable_mul (hgr i)
  unfold vecDot
  rw [integral_finsetSum _ hint]
  exact h

end HDHC.C6
