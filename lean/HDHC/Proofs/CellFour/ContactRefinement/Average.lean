module

public import HDHC.Proofs.Cell.TraceExists
public import HDHC.Proofs.CellFour.ContactRefinement.Squares

/-!
# The averages of a trace over the squares

`Σ_x e⁻¹ ∫_{square x} |g - z_x|² → 0` for the trace `g` of `u ∈ H¹` and its averages `z_x`: by the
Poincaré inequality on the cube behind the square, the sum is at most a multiple of the integral of
`|∇u|²` within `e` of the boundary.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace HDHC.CellB.ContactRefinement

variable {d k : ℕ}

/-- The mean minimizes the mean square distance. -/
theorem integral_sub_mean_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) {z : ℝ}
    (hz : z = (μ.real Set.univ)⁻¹ * ∫ y, g y ∂μ) (h0 : μ.real Set.univ ≠ 0) (c : ℝ) :
    ∫ y, (g y - z) ^ 2 ∂μ ≤ ∫ y, (g y - c) ^ 2 ∂μ := by
  have h1 : Integrable (fun y => (g y - z) ^ 2) μ := (hg.sub (memLp_const z)).integrable_sq
  have h2 : Integrable (fun y => g y - z) μ := (hg.integrable one_le_two).sub (integrable_const z)
  have h3 : ∫ y, (g y - z) ∂μ = 0 := by
    rw [integral_sub (hg.integrable one_le_two) (integrable_const z), integral_const, smul_eq_mul,
      hz]
    field_simp
    ring
  have e : (fun y => (g y - c) ^ 2) =
      fun y => (g y - z) ^ 2 + (2 * (z - c)) * (g y - z) + (z - c) ^ 2 := by
    funext y
    ring
  have h4 : Integrable (fun y => (g y - z) ^ 2 + 2 * (z - c) * (g y - z)) μ :=
    h1.add (h2.const_mul _)
  rw [e, integral_add h4 (integrable_const _), integral_add h1 (h2.const_mul _),
    integral_const_mul, h3, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem average_sq_le [NeZero d] {u : H1Function (cell d).toBox.toSet} {g : Vec d → ℝ}
    (hg : IsTrace (cell d).toBox u g) (x : Terminal d k) {z : ℝ}
    (hz : z = ((cell d).toBox.surface.real ((cell d).square x))⁻¹ *
      ∫ y in (cell d).square x, g y ∂(cell d).toBox.surface) :
    (mesh k)⁻¹ * ∫ y in (cell d).square x, (g y - z) ^ 2 ∂(cell d).toBox.surface ≤
      (2 * BoxPoincare.poincareConst d + 1) *
        ∫ y in (faceCube x).toSet, vecNormSq (u.grad y) := by
  have hm := C6.mesh_pos k
  rw [restrict_square] at hz ⊢
  rw [surface_real_square, ← face_real_univ x] at hz
  have h0 : (face x).real Set.univ ≠ 0 := by
    rw [face_real_univ]
    exact (pow_pos hm _).ne'
  have h1 := integral_sub_mean_sq_le (hg.memL2.mono_measure (face_le_surface x)) hz h0
    (volumeAverage (faceCube x).toSet u.toFun)
  have h2 := BoxPoincare.trace_poincare TraceExists.proof cell_nondegenerate hg
    (Q := faceCube x) hm (faceCube_subset x) (i := x.dir) (s := x.positive) (face_le_surface x)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hm.le)
  refine h3.trans_eq ?_
  change (mesh k)⁻¹ * ((2 * BoxPoincare.poincareConst d + 1) * mesh k * _) = _
  field_simp

theorem integrableOn_vecNormSq_grad {U : Set (Vec d)} (u : H1Function U) :
    IntegrableOn (fun y => vecNormSq (u.grad y)) U := by
  simp only [vecNormSq, vecDot]
  exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)

theorem average_tendsto [NeZero d] {u : H1Function (cell d).toBox.toSet} {g : Vec d → ℝ}
    (hg : IsTrace (cell d).toBox u g) (z : ∀ k, Terminal d k → ℝ)
    (hz : ∀ k x, z k x = ((cell d).toBox.surface.real ((cell d).square x))⁻¹ *
      ∫ y in (cell d).square x, g y ∂(cell d).toBox.surface) :
    Tendsto (fun k => ∑ x : Terminal d k, (mesh k)⁻¹ *
      ∫ y in (cell d).square x, (g y - z k x) ^ 2 ∂(cell d).toBox.surface) atTop (𝓝 0) := by
  set C := 2 * BoxPoincare.poincareConst d + 1 with hC
  set f : Vec d → ℝ := fun y => vecNormSq (u.grad y) with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => vecNormSq_nonneg _
  have hfi : IntegrableOn f (cell d).toBox.toSet := integrableOn_vecNormSq_grad u
  have hC0 : 0 ≤ C := by
    have : 0 ≤ BoxPoincare.poincareConst d := BoxPoincare.poincareConst_nonneg d
    positivity
  have h := ((tendsto_integral_layer hf0 hfi).const_mul ((2 * d : ℕ) : ℝ)).const_mul C
  rw [mul_zero, mul_zero] at h
  refine squeeze_zero (fun k => Finset.sum_nonneg fun x _ => ?_) (fun k => ?_) h
  · exact mul_nonneg (inv_nonneg.2 (C6.mesh_pos k).le) (integral_nonneg fun _ => sq_nonneg _)
  · refine (Finset.sum_le_sum fun x _ => average_sq_le hg x (hz k x)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_integral_faceCube_le hf0 hfi) hC0

end HDHC.CellB.ContactRefinement
