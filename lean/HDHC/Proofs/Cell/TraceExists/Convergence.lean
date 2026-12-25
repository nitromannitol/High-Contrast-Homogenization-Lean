module

public import HDHC.Proofs.Cell.TraceExists

/-!
# Uniform trace bounds, convergence of traces, and smooth approximation up to the boundary

Consequences of `TraceExists` and `TraceUnique` for other targets.

* `integral_trace_sq_le`: `∫_{∂O} g² ≤ (3d/s) ∫_O u² + s ∫_O |∇u|²` for `0 < s ≤` every side.
* `integral_sq_le_face`: `∫_O u² ≤ 2 l_i ∫_F g² + 4 l_i² ∫_O |∂_i u|²` for a face `F` normal to
  `e_i`.
* `exists_smooth_trace_approx`: smooth `φ_n → u` in `H¹(O)` with `φ_n → g` in `L²(∂O)`.
* `tendsto_trace`: `u_n → u` in `H¹(O)` implies convergence of the traces in `L²(∂O)`.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HDHC.TraceBasic

variable {d : ℕ} {O : Box d}

theorem trace_ae_unique (hO : O.IsNondegenerate) {u : H1Function O.toSet} {g h : Vec d → ℝ}
    (hg : IsTrace O u g) (hh : IsTrace O u h) : g =ᵐ[O.surface] h :=
  (TraceUnique.proof d O hO).1 u u g h hg hh (EventuallyEq.refl _ _)

/-- Smooth functions that approximate `u` in `H¹(O)`, and its trace in `L²(∂O)`. -/
theorem exists_smooth_trace_approx (hO : O.IsNondegenerate) {u : H1Function O.toSet}
    {g : Vec d → ℝ} (hg : IsTrace O u g) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u.toFun x) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - u.grad x i)
        2 (volume.restrict O.toSet)) atTop (𝓝 0)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 O.surface) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_approx hO u
  obtain ⟨g', hg', h2, -⟩ := exists_trace_limit hO u hφ h0 h1
  refine ⟨φ, hφ, h0, h1, h2.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [trace_ae_unique hO hg' hg] with x hx
  rw [hx]

/-- **The trace inequality**, with a constant that depends on `d` only. -/
theorem integral_trace_sq_le (hO : O.IsNondegenerate) {u : H1Function O.toSet} {g : Vec d → ℝ}
    (hg : IsTrace O u g) {s : ℝ} (hs : 0 < s) (hsl : ∀ i, s ≤ O.hi i - O.lo i) :
    ∫ x, g x ^ 2 ∂O.surface ≤
      3 * d / s * (∫ x in O.toSet, u.toFun x ^ 2) +
        s * ∫ x in O.toSet, vecNormSq (u.grad x) := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_approx hO u
  obtain ⟨g', hg', -, hb⟩ := exists_trace_limit hO u hφ h0 h1
  have e : ∫ x, g x ^ 2 ∂O.surface = ∫ x, g' x ^ 2 ∂O.surface := by
    refine integral_congr_ae ?_
    filter_upwards [trace_ae_unique hO hg hg'] with x hx
    rw [hx]
  rw [e]
  exact hb s hs hsl

/-- **The bound of `u` by its trace on one face** and the derivative in the normal direction. -/
theorem integral_sq_le_face (hO : O.IsNondegenerate) {u : H1Function O.toSet} {g : Vec d → ℝ}
    (hg : IsTrace O u g) (i : Fin d) (b : Bool) :
    ∫ x in O.toSet, u.toFun x ^ 2 ≤
      2 * (O.hi i - O.lo i) * (∫ x, g x ^ 2 ∂O.faceMeasure i (faceVal O i b)) +
        4 * (O.hi i - O.lo i) ^ 2 * ∫ x in O.toSet, u.grad x i ^ 2 := by
  obtain ⟨φ, hφ, h0, h1, h2⟩ := exists_smooth_trace_approx hO hg
  have hS : ∀ n, MemLp (φ n) 2 (O.faceMeasure i (faceVal O i b)) := fun n =>
    (Box.memLp_surface_of_continuous hO (hφ n).continuous).mono_measure
      (faceMeasure_le_surface O i b)
  have hGm := hg.memL2.mono_measure (faceMeasure_le_surface O i b)
  have h2' : Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2
      (O.faceMeasure i (faceVal O i b))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ (faceMeasure_le_surface O i b)
  have hV : ∀ n, MemLp (φ n) 2 (volume.restrict O.toSet) := fun n =>
    O.memLp_of_continuous (hφ n).continuous
  have hW : ∀ n, MemLp (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1)) 2
      (volume.restrict O.toSet) := fun n =>
    O.memLp_of_continuous (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const)
  exact le_of_tendsto_of_tendsto' (tendsto_integral_sq hV u.memL2 h0)
    (((tendsto_integral_sq hS hGm h2').const_mul _).add
      ((tendsto_integral_sq hW (u.gradMemL2 i) (h1 i)).const_mul _))
    fun n => smooth_sq_le_face hO (hφ n) i b

/-- **Convergence of traces.** If `u_n → u` in `H¹(O)`, the traces converge in `L²(∂O)`. -/
theorem tendsto_trace (hO : O.IsNondegenerate) {u : H1Function O.toSet} {g : Vec d → ℝ}
    (hg : IsTrace O u g) {v : ℕ → H1Function O.toSet} {h : ℕ → Vec d → ℝ}
    (hh : ∀ n, IsTrace O (v n) (h n))
    (h0 : Tendsto (fun n => eLpNorm (fun x => (v n).toFun x - u.toFun x) 2
      (volume.restrict O.toSet)) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm (fun x => (v n).grad x i - u.grad x i) 2
      (volume.restrict O.toSet)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => h n x - g x) 2 O.surface) atTop (𝓝 0) := by
  obtain ⟨r, hr, hrl⟩ := exists_le_side hO
  have hm : ∀ n, MemLp (fun x => h n x - g x) 2 O.surface := fun n => (hh n).memL2.sub hg.memL2
  refine tendsto_eLpNorm_of_tendsto_integral_sq hm ?_
  have hw : ∀ n, IsTrace O ((v n).comb u (-1)) (fun x => h n x - g x) := fun n => by
    simpa [sub_eq_add_neg] using IsTrace.comb hO (hh n) hg (-1)
  have hA : Tendsto (fun n => ∫ x in O.toSet, ((v n).comb u (-1)).toFun x ^ 2) atTop (𝓝 0) := by
    have h := tendsto_integral_sq_zero (fun n => (v n).memL2.sub u.memL2) h0
    simpa [H1Function.comb_toFun, sub_eq_add_neg] using h
  have hB : Tendsto (fun n => ∫ x in O.toSet, vecNormSq (((v n).comb u (-1)).grad x)) atTop
      (𝓝 0) := by
    simp only [integral_vecNormSq_grad]
    have h := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_integral_sq_zero (fun n => ((v n).gradMemL2 i).sub (u.gradMemL2 i)) (h1 i)
    simpa [H1Function.comb_grad, sub_eq_add_neg] using h
  have hlim := (hA.const_mul (3 * d / r)).add (hB.const_mul r)
  simp only [mul_zero, add_zero] at hlim
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
    (fun n => integral_trace_sq_le hO (hw n) hr hrl) hlim

end HDHC.TraceBasic
