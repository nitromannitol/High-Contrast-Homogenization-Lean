module

public import HDHC.Statements.Cell.TraceSubBox
public import HDHC.Proofs.Cell.TraceExists.Convergence
public import HDHC.Proofs.Cell.TraceSubBox.Geometry

/-!
# `TraceSubBox`: traces on a box in a box

Target `HDHC.TraceSubBox.Stmt`.

`trace_ae_eq_of_common` is used beyond the target: the traces of two restrictions of one function
agree on every common part of the two boundaries, in particular on a face that two adjacent boxes
share.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HDHC

open TraceBasic

namespace TraceBasic

variable {d : ℕ}

/-- **Traces of restrictions agree on common parts of boundaries.** Let `v, v'` be the restrictions
of `u ∈ H¹(Q)` to two boxes `O, O'` in `Q`, with traces `h, h'`, and `μ` a part of both surface
measures. Then `h = h'` almost everywhere for `μ`. -/
theorem trace_ae_eq_of_common {Q O O' : Box d} (hQ : Q.IsNondegenerate) (hO : O.IsNondegenerate)
    (hO' : O'.IsNondegenerate) (hOQ : O.toSet ⊆ Q.toSet) (hOQ' : O'.toSet ⊆ Q.toSet)
    (u : H1Function Q.toSet) {v : H1Function O.toSet} {v' : H1Function O'.toSet}
    {h h' : Vec d → ℝ} (hv : IsTrace O v h) (hv' : IsTrace O' v' h')
    (e : v.toFun =ᵐ[volume.restrict O.toSet] u.toFun)
    (e' : v'.toFun =ᵐ[volume.restrict O'.toSet] u.toFun)
    {μ : Measure (Vec d)} (hμ : μ ≤ O.surface) (hμ' : μ ≤ O'.surface) :
    h =ᵐ[μ] h' := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_approx hQ u
  have key : ∀ (P : Box d), P.IsNondegenerate → P.toSet ⊆ Q.toSet →
      ∀ (w : H1Function P.toSet) (k : Vec d → ℝ), IsTrace P w k →
      w.toFun =ᵐ[volume.restrict P.toSet] u.toFun →
      Tendsto (fun n => eLpNorm (fun x => φ n x - k x) 2 P.surface) atTop (𝓝 0) := by
    intro P hP hPQ w k hw ew
    have hle : volume.restrict P.toSet ≤ volume.restrict Q.toSet := Measure.restrict_mono hPQ le_rfl
    let uP : H1Function P.toSet := H1Function.ofLib (u.toLib.restrict P.isOpen_toSet hPQ)
    have huP : uP.toFun =ᵐ[volume.restrict P.toSet] w.toFun := ew.symm
    have hg := grad_ae_eq P.isOpen_toSet uP w huP
    have h0' : Tendsto (fun n => eLpNorm (fun x => φ n x - w.toFun x) 2
        (volume.restrict P.toSet)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
        fun n => (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ hle)
      filter_upwards [ew] with x hx
      rw [hx]
    have h1' : ∀ i, Tendsto (fun n => eLpNorm (fun x =>
        (fderiv ℝ (φ n) x) (Pi.single i 1) - w.grad x i) 2 (volume.restrict P.toSet))
        atTop (𝓝 0) := by
      intro i
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 i)
        (fun _ => zero_le) fun n => (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ hle)
      filter_upwards [hg] with x hx
      rw [← hx]
      rfl
    exact tendsto_trace hP hw (fun n => isTrace_ofSmooth hP (hφ n)) h0' h1'
  have t := key O hO hOQ v h hv e
  have t' := key O' hO' hOQ' v' h' hv' e'
  have hzero : eLpNorm (h - h') 2 μ = 0 := by
    have hlim := t.add t'
    rw [add_zero] at hlim
    refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) zero_le
    have e1 : h - h' = (fun x => φ n x - h' x) - fun x => φ n x - h x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [e1]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [add_comm]
    exact add_le_add (eLpNorm_mono_measure _ hμ) (eLpNorm_mono_measure _ hμ')
  rw [eLpNorm_eq_zero_iff two_ne_zero] at hzero
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.1 hx

end TraceBasic

theorem TraceSubBox.proof : TraceSubBox.Stmt := by
  intro d O Q hO hQ hOQ
  have hsurf := surface_restrict_boundary hO hQ hOQ
  have hle : O.surface.restrict Q.boundary ≤ Q.surface := by
    rw [hsurf]
    exact Measure.restrict_le_self
  refine ⟨hsurf, fun u g hu v h hv e => ?_, fun v h hv h0 => ?_⟩
  · exact trace_ae_eq_of_common hQ hO hQ hOQ subset_rfl u hv hu e (EventuallyEq.refl _ _)
      Measure.restrict_le_self hle
  have hOm : MeasurableSet O.toSet := O.measurableSet_toSet
  have hbm : ∀ P : Box d, MeasurableSet P.boundary := fun P =>
    P.isCompact_closedSet.measurableSet.diff P.measurableSet_toSet
  have hres : (volume.restrict Q.toSet).restrict O.toSet = volume.restrict O.toSet := by
    rw [Measure.restrict_restrict hOm, inter_eq_left.2 hOQ]
  have hmem : ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict O.toSet) →
      MemLp (O.toSet.indicator f) 2 (volume.restrict Q.toSet) := fun f hf =>
    (memLp_indicator_iff_restrict hOm).2 (by rwa [hres])
  have hint : ∀ f : Vec d → ℝ, ∫ x in Q.toSet, O.toSet.indicator f x = ∫ x in O.toSet, f x := by
    intro f
    rw [integral_indicator hOm, hres]
  have hgi : ∀ (x : Vec d) (i : Fin d), O.toSet.indicator v.grad x i =
      O.toSet.indicator (fun y => v.grad y i) x := fun x i => by
    by_cases hx : x ∈ O.toSet <;> simp [hx]
  -- on `∂O` the trace vanishes off `∂Q`
  have hvan : ∀ᵐ x ∂O.surface, x ∉ Q.boundary → h x = 0 := by
    have h1 := (ae_restrict_iff' ((hbm O).diff (hbm Q))).1 h0
    filter_upwards [h1, Box.ae_surface_mem_boundary hO] with x hx hxO hxQ
    exact hx ⟨hxO, hxQ⟩
  have hweak : ∀ i : Fin d, HasWeakPartialDerivOn Q.toSet i (O.toSet.indicator v.toFun)
      (fun x => O.toSet.indicator v.grad x i) := by
    intro i φ hφ hc hs
    have hD : ∀ x, divergence (fun y => (Pi.single i (φ y) : Vec d)) x =
        (fderiv ℝ φ x) (Pi.single i 1) := by
      intro x
      have hf : HasFDerivAt (fun y => (Pi.single i (φ y) : Vec d))
          (ContinuousLinearMap.pi fun j => if j = i then fderiv ℝ φ x else 0) x := by
        refine hasFDerivAt_pi.2 fun j => ?_
        by_cases hj : j = i
        · subst hj
          simpa using ((hφ.differentiable (by simp)) x).hasFDerivAt
        · simpa [hj] using hasFDerivAt_const (0 : ℝ) x
      unfold divergence
      rw [hf.fderiv]
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_
      · simp [hj]
      · simp
    have hG := hv.green _ (contDiff_single i hφ)
    have hb : ∫ x, h x * vecDot (Pi.single i (φ x)) (O.outerNormal x) ∂O.surface = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hvan] with x hx
      rw [Pi.zero_apply, vecDot_single]
      by_cases hxQ : x ∈ Q.boundary
      · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxQ.2 (hs hm)
        rw [this, zero_mul, mul_zero]
      · rw [hx hxQ, zero_mul]
    rw [hb] at hG
    have hvd : ∀ (w : Vec d) (c : ℝ), vecDot w (Pi.single i c) = c * w i := fun w c => by
      simp [vecDot, Pi.single_apply, mul_comm]
    simp only [hD, hvd] at hG
    have hi1 : Integrable (fun x => v.toFun x * (fderiv ℝ φ x) (Pi.single i 1))
        (volume.restrict O.toSet) :=
      v.memL2.integrable_mul (O.memLp_of_continuous
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
    have hi2 : Integrable (fun x => φ x * v.grad x i) (volume.restrict O.toSet) :=
      (O.memLp_of_continuous hφ.continuous).integrable_mul (v.gradMemL2 i)
    rw [integral_add hi1 hi2] at hG
    have e1 : (fun x => O.toSet.indicator v.toFun x * (fderiv ℝ φ x) (Pi.single i 1)) =
        O.toSet.indicator fun x => v.toFun x * (fderiv ℝ φ x) (Pi.single i 1) := by
      funext x
      by_cases hx : x ∈ O.toSet <;> simp [hx]
    have e2 : (fun x => O.toSet.indicator v.grad x i * φ x) =
        O.toSet.indicator fun x => φ x * v.grad x i := by
      funext x
      by_cases hx : x ∈ O.toSet <;> simp [hx, mul_comm]
    rw [e1, e2, hint, hint]
    exact eq_neg_of_add_eq_zero_left hG
  let w : H1Function Q.toSet :=
    { toFun := O.toSet.indicator v.toFun
      grad := O.toSet.indicator v.grad
      memL2 := hmem _ v.memL2
      gradMemL2 := fun i => by
        simp only [hgi]
        exact hmem _ (v.gradMemL2 i)
      hasWeakGradient := hweak }
  refine ⟨w, rfl, rfl, ?_, fun Φ hΦ => ?_⟩
  · refine (memLp_indicator_iff_restrict (hbm O)).2 ?_
    rw [← hsurf]
    exact hv.memL2.restrict _
  have e1 : ∫ x in Q.toSet, (w.toFun x * divergence Φ x + vecDot (w.grad x) (Φ x)) =
      ∫ x in O.toSet, (v.toFun x * divergence Φ x + vecDot (v.grad x) (Φ x)) := by
    rw [← hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ O.toSet <;> simp [w, hx, vecDot]
  have e2 : ∫ x, h x * vecDot (Φ x) (O.outerNormal x) ∂O.surface =
      ∫ x in Q.boundary, h x * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hvan] with x hx hxQ
    simp [hx hxQ]
  have e3 : ∫ x, O.boundary.indicator h x * vecDot (Φ x) (Q.outerNormal x) ∂Q.surface =
      ∫ x in O.boundary, h x * vecDot (Φ x) (Q.outerNormal x) ∂Q.surface := by
    rw [← integral_indicator (hbm O)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ O.boundary <;> simp [hx]
  rw [e1, hv.green Φ hΦ, e2, e3, ← hsurf]
  refine integral_congr_ae ?_
  filter_upwards [outerNormal_ae_eq hO hQ hOQ] with x hx
  rw [hx]

end HDHC
