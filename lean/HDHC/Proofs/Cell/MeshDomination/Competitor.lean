module

public import HDHC.Proofs.Cell.MeshDomination.Approx
public import HDHC.Proofs.Cell.MeshDomination.Faces
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.CellPrice

/-!
# The price of a cell against smooth pairs

Helpers for `MeshDomination.Stmt` and `MeshLimit.Stmt`, Proposition `c:l2.2`: by Lemma 2.1
(`CellPrice.Stmt`) the price is nonnegative, and every smooth pair `(∇u, j)` with `div j = 0` is a
competitor, whose contact terms are bounded by the oscillation of `u` on the squares and by the
normal component of `j`.
-/

public section

open MeasureTheory Matrix

namespace HDHC.MeshDomination

variable {d n : ℕ}

theorem isEllipticOn_unitCell (a : CoeffSpace d) (z : Fin d → ℤ) :
    IsEllipticOn (unitCell z).toBox.toSet a.field := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
    exact (h.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
  · obtain ⟨lam, Lam, -, -, h⟩ := a.exists_elliptic (unitCell z)
    exact ⟨lam, Lam, h⟩

theorem isValid_contacts (hc : CellContacts.Stmt) (z : Fin d → ℤ) (n : ℕ) :
    ((unitCell z).contacts n (mesh n)⁻¹).IsValid (unitCell z).toBox :=
  (hc d (unitCell z) one_pos n _ (inv_pos.2 (mesh_pos n))).1

theorem surface_real_square (hc : CellContacts.Stmt) (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell z).toBox.surface.real ((unitCell z).square x) = contactArea d n := by
  rw [(hc d (unitCell z) one_pos n _ (inv_pos.2 (mesh_pos n))).2 x,
    show (unitCell z).side = 1 from rfl, one_pow, mul_one]

/-- A square of a cell lies on its boundary. -/
theorem notMem_of_mem_square {z : Fin d → ℤ} {x : Terminal d n} {y : Vec d}
    (hy : y ∈ (unitCell z).square x) : y ∉ (unitCell z).toSet := by
  intro h
  have h1 := h x.dir
  have h2 := ((mem_square_iff z x y).1 hy).1
  rw [point_dir] at h2
  change intVec z x.dir - 1 / 2 < y x.dir ∧ y x.dir < intVec z x.dir + 1 / 2 at h1
  unfold Terminal.sign at h2
  cases hp : x.positive <;> rw [hp] at h2 <;> norm_num at h2 <;> linarith [h1.1, h1.2]

/-- The finiteness of the surface measure of a unit cell. -/
theorem isFiniteMeasure_surface (z : Fin d → ℤ) :
    IsFiniteMeasure (unitCell z).toBox.surface := by
  refine ⟨?_⟩
  have h : ∀ i t, IsFiniteMeasure ((unitCell z).toBox.faceMeasure i t) := fun i t =>
    (unitCell z).toBox.isFiniteMeasure_faceMeasure i t
  simp only [Box.surface, Measure.coe_finsetSum, Finset.sum_apply, Measure.add_apply]
  exact ENNReal.sum_lt_top.2 fun i _ =>
    ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩

/-- The price is the least of the energies (2.3), for the cell `C_z`. -/
theorem isLeast_price (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field z Λ)
    (f h : Terminal d n → ℝ) (hh : IsZeroTotal h) :
    IsLeast {r : ℝ | ∃ (u : H1Function (unitCell z).toBox.toSet) (g : Vec d → ℝ)
      (j : Vec d → Vec d) (b : Vec d → ℝ), IsTrace (unitCell z).toBox u g ∧
        IsNormalTrace (unitCell z).toBox j b ∧
        (∀ x, ∫ y in (unitCell z).square x, b y ∂(unitCell z).toBox.surface = h x) ∧
        r = contactEnergy (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field
          (fun y => (u.grad y, j y)) f g b} (price Λ f h) :=
  hP d (unitCell z).toBox (unitCell_isNondegenerate z) a.field (isEllipticOn_unitCell a z) _ _
    (isValid_contacts hc z n) Λ hΛ f h hh

/-- The contact part of the energy (2.3) is nonnegative. -/
theorem contactTerms_nonneg (O : Box d) (S : Terminal d n → Set (Vec d)) (f : Terminal d n → ℝ)
    (g b : Vec d → ℝ) :
    0 ≤ ∑ x, ((mesh n)⁻¹ * ∫ y in S x, (f x - g y) ^ 2 ∂O.surface +
      (mesh n)⁻¹⁻¹ * ∫ y in S x, b y ^ 2 ∂O.surface) := by
  refine Finset.sum_nonneg fun x _ => add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_)
  · exact inv_nonneg.2 (mesh_pos n).le
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact inv_nonneg.2 (inv_nonneg.2 (mesh_pos n).le)
  · exact integral_nonneg fun _ => sq_nonneg _

theorem price_nonneg (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field z Λ)
    (f h : Terminal d n → ℝ) (hh : IsZeroTotal h) : 0 ≤ price Λ f h := by
  obtain ⟨u, g, j, b, -, -, -, he⟩ := (isLeast_price hP hc a z hΛ f h hh).1
  obtain ⟨-, lam, Lam, hell⟩ := isEllipticOn_unitCell a z
  rw [he]
  exact add_nonneg (integral_nonneg_of_ae (hell.mono fun x hx => pairEnergy_nonneg hx _))
    (contactTerms_nonneg _ _ _ _ _)

/-- A smooth field that is divergence free in the cell has its normal component as normal
trace. -/
theorem isNormalTrace_smooth (z : Fin d → ℤ) {j : Vec d → Vec d}
    (hj : ContDiff ℝ (⊤ : ℕ∞) j) (hdiv : ∀ x ∈ (unitCell z).toSet, divergence j x = 0) :
    IsNormalTrace (unitCell z).toBox j
      (fun y => vecDot (j y) ((unitCell z).toBox.outerNormal y)) := by
  have hO := unitCell_isNondegenerate (d := d) z
  refine ⟨memLp_pi_iff.2 fun i => (unitCell z).toBox.memLp_of_continuous
    ((continuous_apply i).comp hj.continuous), Box.memLp_normal hO hj.continuous,
    fun φ hφ => ?_⟩
  have h := (isTrace_ofSmooth hO hφ).green j hj
  refine Eq.trans ?_ (h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)))
  · refine setIntegral_congr_fun (unitCell z).toBox.measurableSet_toSet fun y hy => ?_
    change vecDot (j y) (smoothGrad φ y) = φ y * divergence j y + vecDot (smoothGrad φ y) (j y)
    rw [hdiv y hy, mul_zero, zero_add, vecDot_eq_dotProduct, vecDot_eq_dotProduct,
      dotProduct_comm]
  · exact mul_comm _ _

/-- **The smooth competitor.** Let `u` and `j` be smooth with `div j = 0` in the cell, let `h(x)` be
the flux of `j` through the square of `x`, and let `|f(x) - u| ≤ α` and `|j · n| ≤ β` on the
squares. Then `h` has total zero and
`𝒬_Λ(f, h) ≤ ∫_C |(∇u, j)|²_𝓜 + 2 d (ε⁻¹ α² + ε β²)`. -/
theorem price_le_of_smooth (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field z Λ)
    {u : Vec d → ℝ} {j : Vec d → Vec d} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hj : ContDiff ℝ (⊤ : ℕ∞) j) (hdiv : ∀ x ∈ (unitCell z).toSet, divergence j x = 0)
    {f h : Terminal d n → ℝ}
    (hh : ∀ x, ∫ y in (unitCell z).square x,
      vecDot (j y) ((unitCell z).toBox.outerNormal y) ∂(unitCell z).toBox.surface = h x)
    {α β : ℝ} (hα : ∀ x, ∀ y ∈ (unitCell z).square x, |f x - u y| ≤ α)
    (hβ : ∀ x : Terminal d n, ∀ y ∈ (unitCell z).square x, |vecDot (j y) x.normal| ≤ β) :
    IsZeroTotal h ∧ price Λ f h ≤
      (∫ y in (unitCell z).toSet, pairEnergy (a.field y) (smoothGrad u y, j y)) +
        2 * d * ((mesh n)⁻¹ * α ^ 2 + mesh n * β ^ 2) := by
  have hO := unitCell_isNondegenerate (d := d) z
  have hfin := isFiniteMeasure_surface (d := d) z
  have hv := isValid_contacts (d := d) hc z n
  have hj' := isNormalTrace_smooth z hj hdiv
  have hzero : IsZeroTotal h := by
    have h1 := hj'.green (fun _ => 1) contDiff_const
    have h2 : (fun y => vecDot (j y) fun i => (fderiv ℝ (fun _ : Vec d => (1 : ℝ)) y)
        (Pi.single i 1)) = fun _ => 0 := by
      funext y
      simp [vecDot]
    simp only [h2, integral_zero, mul_one] at h1
    exact (Finset.sum_congr rfl fun x _ => (hh x).symm).trans
      ((hv.integral_eq_sum (hj'.memL2.integrable one_le_two)).symm.trans h1.symm)
  refine ⟨hzero, ?_⟩
  refine ((isLeast_price hP hc a z hΛ f h hzero).2 ⟨H1Function.ofSmooth hO hu, u, j, _,
    isTrace_ofSmooth hO hu, hj', hh, rfl⟩).trans (add_le_add le_rfl ?_)
  have harea : ∑ x : Terminal d n, (unitCell z).toBox.surface.real ((unitCell z).square x) =
      2 * d := by
    have h1 := hv.integral_eq_sum (F := fun _ => (1 : ℝ)) (integrable_const _)
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h1
    rw [← surface_real_univ (d := d) z, h1]
    rfl
  have hbound : ∀ (x : Terminal d n) (w : Vec d → ℝ) (C : ℝ),
      MemLp w 2 (unitCell z).toBox.surface → (∀ y ∈ (unitCell z).square x, |w y| ≤ C) →
      ∫ y in (unitCell z).square x, w y ^ 2 ∂(unitCell z).toBox.surface ≤
        C ^ 2 * (unitCell z).toBox.surface.real ((unitCell z).square x) := by
    intro x w C hw hC
    refine (setIntegral_mono_on (hw.restrict _).integrable_sq (integrableOn_const
      (C := C ^ 2) (measure_ne_top _ _)) (measurableSet_square z x) fun y hy => ?_).trans
        (le_of_eq ?_)
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC y hy) 2
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← harea, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  change (mesh n)⁻¹ * ∫ y in (unitCell z).square x, (f x - u y) ^ 2 ∂(unitCell z).toBox.surface +
    (mesh n)⁻¹⁻¹ * ∫ y in (unitCell z).square x,
      vecDot (j y) ((unitCell z).toBox.outerNormal y) ^ 2 ∂(unitCell z).toBox.surface ≤ _
  have h1 := hbound x (fun y => f x - u y) α
    ((memLp_const (f x)).sub (Box.memLp_surface_of_continuous hO hu.continuous)) (hα x)
  have h2 := hbound x (fun y => vecDot (j y) ((unitCell z).toBox.outerNormal y)) β hj'.memL2
    fun y hy => by
      rw [outerNormal_square z x hy]
      exact hβ x y hy
  rw [inv_inv, mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (mesh_pos n).le)).trans (le_of_eq ?_)
    ring
  · refine (mul_le_mul_of_nonneg_left h2 (mesh_pos n).le).trans (le_of_eq ?_)
    ring

end HDHC.MeshDomination
