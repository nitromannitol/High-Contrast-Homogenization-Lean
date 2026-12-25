module

public import HDHC.Proofs.Cell.Closing
public import HDHC.Defs.Cell.RefinedFields

/-!
# Helpers for `InteriorTestSmooth`: the contact term

On the square of a terminal `x` the map `G(y, g)` at the trace `g` of the extension is compared with
`G(x, v(x))`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.CellD.InteriorTestSmooth

variable {d n m : ℕ}

theorem closedSet_eq : (unitCell (0 : Fin d → ℤ)).toBox.closedSet = closedCell d := by
  ext x
  simp only [Box.closedSet, Cube.toBox, unitCell, closedCell, Set.mem_ofPred_eq, abs_le, intVec,
    Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]

theorem measurableSet_square (x : Terminal d n) :
    MeasurableSet ((unitCell (0 : Fin d → ℤ)).square x) :=
  (CellContacts.proof d (unitCell 0) one_pos n 1 one_pos).1.measurable x

theorem real_square (x : Terminal d n) :
    (unitCell (0 : Fin d → ℤ)).toBox.surface.real ((unitCell 0).square x) = contactArea d n := by
  rw [(CellContacts.proof d (unitCell 0) one_pos n 1 one_pos).2 x]
  simp [unitCell]

theorem square_mem {x : Terminal d n} {y : Vec d}
    (hy : y ∈ (unitCell (0 : Fin d → ℤ)).square x) : y ∈ closedCell d := by
  rw [← closedSet_eq]
  exact C6.square_subset_cell_boundary 0 x hy |>.1

/-- The distance of a point of a square to its center. -/
theorem eucDist_square_le {x : Terminal d n} {y : Vec d}
    (hy : y ∈ (unitCell (0 : Fin d → ℤ)).square x) : eucDist x.point y ≤ √d * mesh n := by
  have hε := mesh_pos n
  have hp : ∀ j, (unitCell (0 : Fin d → ℤ)).position x j = x.point j := fun j => by
    rw [PatchTestsAux.position_apply]; simp
  have h : ∀ j, |x.point j - y j| ≤ mesh n := by
    intro j
    by_cases hj : j = x.dir
    · subst hj
      rw [hy.1, hp, sub_self, abs_zero]
      exact hε.le
    · have h1 := hy.2 j hj
      rw [hp, abs_sub_comm] at h1
      simp only [unitCell, one_mul] at h1
      linarith
  rw [eucDist, ← Real.sqrt_sq hε.le, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc vecNormSq (x.point - y) ≤ ∑ _j : Fin d, mesh n ^ 2 := by
        change ∑ j, (x.point - y) j * (x.point - y) j ≤ _
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = d * mesh n ^ 2 := by simp

section Trace

variable {μ : Measure (Vec d)} [IsFiniteMeasure μ] {g : Fin m → Vec d → ℝ}

theorem memLp_norm_sub (hg : ∀ i, MemLp (g i) 2 μ) (b : Volt m) :
    MemLp (fun y => ‖b - voltOf g y‖) 2 μ := by
  have hm : AEStronglyMeasurable (voltOf g) μ :=
    ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i => (hg i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hL : MemLp (voltOf g) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp only [EuclideanSpace.norm_sq_eq, voltOf]
    exact integrable_finsetSum _ fun i _ => (hg i).norm.integrable_sq
  exact ((memLp_const b).sub hL).norm

theorem integral_norm_sub_sq (hg : ∀ i, MemLp (g i) 2 μ) (b : Volt m) :
    ∫ y, ‖b - voltOf g y‖ ^ 2 ∂μ = ∑ i, ∫ y, (b i - g i y) ^ 2 ∂μ := by
  have h : ∀ i, Integrable (fun y => (b i - g i y) ^ 2) μ := fun i =>
    ((memLp_const (b i)).sub (hg i)).integrable_sq
  rw [← integral_finsetSum _ fun i _ => h i]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [EuclideanSpace.norm_sq_eq, voltOf]

theorem integral_norm_sub_le (hg : ∀ i, MemLp (g i) 2 μ) (b : Volt m) :
    ∫ y, ‖b - voltOf g y‖ ∂μ ≤ √(μ.real Set.univ) * √(∫ y, ‖b - voltOf g y‖ ^ 2 ∂μ) := by
  have h := C6.abs_integral_mul_le (memLp_const (μ := μ) (1 : ℝ)) (memLp_norm_sub hg b)
  simpa using h

end Trace

/-- The contact part `Σ_x ε⁻¹ ∫_x |v(x) - g|²` of the energy. -/
noncomputable def contactPart (v : Terminal d n → Volt m) (g : Fin m → Vec d → ℝ) : ℝ :=
  ∑ x, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x, ‖v x - voltOf g y‖ ^ 2
    ∂(unitCell (0 : Fin d → ℤ)).toBox.surface

theorem contactPart_nonneg (v : Terminal d n → Volt m) (g : Fin m → Vec d → ℝ) :
    0 ≤ contactPart v g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (mesh_pos n).le)
    (integral_nonneg fun _ => sq_nonneg _)

/-- One square. -/
theorem abs_square_term_le {v : Terminal d n → Volt m} {g : Fin m → Vec d → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (unitCell (0 : Fin d → ℤ)).toBox.surface)
    {G : Vec d → Volt m → Volt m} {κ L M : ℝ} (hG : IsTestFunction κ L M G) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (x : Terminal d n) {J : ℝ}
    (hJ : J = (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x, ‖v x - voltOf g y‖ ^ 2
      ∂(unitCell (0 : Fin d → ℤ)).toBox.surface) :
    |(mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
        inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y))
          ∂(unitCell (0 : Fin d → ℤ)).toBox.surface| ≤
      L * J + κ * √d * √(mesh n) * (√(contactArea d n) * (M + ‖v x‖) * √J) := by
  set μ := (unitCell (0 : Fin d → ℤ)).toBox.surface.restrict ((unitCell 0).square x) with hμ
  have hε := mesh_pos n
  have hg' : ∀ i, MemLp (g i) 2 μ := fun i => (hg i).restrict _
  have hr : μ.real Set.univ = contactArea d n := by
    rw [hμ, measureReal_restrict_apply_univ, real_square]
  set I := ∫ y, ‖v x - voltOf g y‖ ^ 2 ∂μ with hI
  have hIJ : I = mesh n * J := by rw [hJ]; field_simp
  have hN := memLp_norm_sub hg' (v x)
  set A := κ * (√d * mesh n) * (M + ‖v x‖) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : |∫ y, inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y)) ∂μ| ≤
      ∫ y, (L * ‖v x - voltOf g y‖ ^ 2 + A * ‖v x - voltOf g y‖) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hN.integrable_sq.const_mul L).add
      ((hN.integrable one_le_two).const_mul A)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_square x)] with y hy
    have hyc := square_mem hy
    have h2 := hG.lipschitz y hyc (v x) (voltOf g y)
    have h3 := (hG.spatial x.point x.point_mem y hyc (v x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (eucDist_square_le hy) hκ)
        (add_nonneg hM (norm_nonneg (v x))))
    have h4 : ‖G x.point (v x) - G y (voltOf g y)‖ ≤ A + L * ‖v x - voltOf g y‖ := by
      rw [← sub_add_sub_cancel _ (G y (v x)) _]
      exact (norm_add_le _ _).trans (add_le_add h3 h2)
    calc ‖inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y))‖
        ≤ ‖v x - voltOf g y‖ * ‖G x.point (v x) - G y (voltOf g y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v x - voltOf g y‖ * (A + L * ‖v x - voltOf g y‖) :=
          mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = _ := by ring
  rw [integral_add (hN.integrable_sq.const_mul L) ((hN.integrable one_le_two).const_mul A),
    integral_const_mul, integral_const_mul] at h1
  have h5 := integral_norm_sub_le hg' (v x)
  rw [hr, ← hI, hIJ, Real.sqrt_mul hε.le] at h5
  rw [← hI, hIJ] at h1
  rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
  calc (mesh n)⁻¹ * |∫ y, inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y)) ∂μ|
      ≤ (mesh n)⁻¹ * (L * (mesh n * J) + A * (√(contactArea d n) * (√(mesh n) * √J))) :=
        mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h5 hA0))) (inv_pos.2 hε).le
    _ = _ := by rw [hA]; field_simp

/-- The contact term, summed over the squares. -/
theorem abs_contact_term_le {v : Terminal d n → Volt m} {g : Fin m → Vec d → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (unitCell (0 : Fin d → ℤ)).toBox.surface)
    {G : Vec d → Volt m → Volt m} {κ L M : ℝ} (hG : IsTestFunction κ L M G) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) :
    |∑ x, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
        inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y))
          ∂(unitCell (0 : Fin d → ℤ)).toBox.surface| ≤
      L * contactPart v g + κ * √d * √(mesh n) *
        (√(2 * (2 * d * M ^ 2 + areaNormSq v)) * √(contactPart v g)) := by
  have hω := contactArea_pos d n
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ =>
    abs_square_term_le hg hG hκ hM x rfl).trans ?_)
  rw [Finset.sum_add_distrib]
  refine add_le_add (Finset.mul_sum _ _ _).ge ((Finset.mul_sum _ _ _).ge.trans
    (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))))
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have e : ∀ x : Terminal d n, 0 ≤ (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
      ‖v x - voltOf g y‖ ^ 2 ∂(unitCell (0 : Fin d → ℤ)).toBox.surface := fun x =>
    mul_nonneg (inv_nonneg.2 (mesh_pos n).le) (integral_nonneg fun _ => sq_nonneg _)
  simp only [fun x => Real.sq_sqrt (e x)]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  calc ∑ x, (√(contactArea d n) * (M + ‖v x‖)) ^ 2
      ≤ ∑ x, (contactArea d n * (2 * M ^ 2) + 2 * (contactArea d n * ‖v x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt hω.le]
        nlinarith [mul_nonneg hω.le (sq_nonneg (M - ‖v x‖))]
    _ = 2 * (2 * d * M ^ 2 + areaNormSq v) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_contactArea, ← Finset.mul_sum, areaNormSq]
        ring

end HDHC.CellD.InteriorTestSmooth
