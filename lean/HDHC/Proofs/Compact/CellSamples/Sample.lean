module

public import HDHC.Defs.Compact.Fields
public import HDHC.Proofs.Compact.FieldRegularity.Interp
public import HDHC.Proofs.Compact.FieldRegularity.Flux
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Means of the two fields and sums of cell moments, on one sample

The deterministic part. The mean of `F = ∇Φ` or of `J` with the kernel of an ellipsoid of shortest
radius `l ≥ 1` differs from the sum of the cell moments by at most `(C / (l² det L)) Σ B z` in
square, where `B z` bounds the pair near the cell `C_z` and `z` runs over the at most `C det L`
cells near the ellipsoid. For `F` the sum is by parts over the faces: on a face, the mean of `Φ`
differs from the mean of the voltage, and the difference is shared by the two cells.

Main result: `CellSampling.sample_error_le`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ContDiff

namespace HDHC.CellSampling

open FieldInterp PairFields

variable {d n : ℕ}

/-! ## The kernel -/

/-- The kernel of the mean at `y`, as a function of the point of integration. -/
noncomputable def sampleKernel (χ : Vec d → ℝ) (L : Mat d) (y x : Vec d) : ℝ :=
  L.det⁻¹ * χ (L⁻¹ *ᵥ (y - x))

theorem vecNormSq_lt_one {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {u : Vec d} (h : χ u ≠ 0) :
    vecNormSq u < 1 := by
  obtain ⟨w, hw, e⟩ := hχ.support (subset_tsupport χ h)
  rw [zero_add, one_mulVec] at e
  rwa [e]

theorem sq_le_vecNormSq (u : Vec d) (i : Fin d) : u i ^ 2 ≤ vecNormSq u := by
  unfold vecNormSq vecDot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem abs_lt_one_of_kernel {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {u : Vec d} (h : χ u ≠ 0)
    (i : Fin d) : |u i| < 1 := by
  have h1 := (sq_le_vecNormSq u i).trans_lt (vecNormSq_lt_one hχ h)
  exact (sq_lt_one_iff_abs_lt_one _).1 h1

theorem abs_le_one_of_isKernel {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) (u : Vec d) : |χ u| ≤ 1 := by
  have := hχ.deriv_le 0 (by norm_num) Fin.elim0 u
  simpa [coordDeriv] using this

theorem abs_sub_le_of_isKernel {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) (a b : Vec d) :
    |χ a - χ b| ≤ d * ‖a - b‖ := by
  have hdiff : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have h1 : ∀ x (j : Fin d), |fderiv ℝ χ x (Pi.single j 1)| ≤ 1 := by
    intro x j
    have := hχ.deriv_le 1 (by norm_num) (fun _ => j) x
    rw [coordDeriv, iteratedFDeriv_one_apply] at this
    simp only [one_mulVec] at this
    rwa [fderiv_comp_add_left, add_zero] at this
  have hb : ∀ x, ‖fderiv ℝ χ x‖ ≤ d := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun w => ?_
    have hw : fderiv ℝ χ x w = ∑ j, w j * fderiv ℝ χ x (Pi.single j 1) := by
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (Pi.single j (w j) : Vec d) = w j • Pi.single j 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul]
    rw [hw, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => ‖w‖) fun j _ => ?_).trans_eq (by simp)
    rw [abs_mul, ← mul_one ‖w‖]
    exact mul_le_mul (norm_le_pi_norm w j) (h1 x j) (abs_nonneg _) (norm_nonneg _)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := χ) (s := Set.univ)
    (fun x _ => hdiff x) (fun x _ => hb x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-! ## The radius of the ellipsoid -/

theorem abs_inv_mulVec_le {L : Mat d} (hL : L.PosDef) {l : ℝ} (hl : 1 ≤ l) (h : HasRadiusGE L l)
    {u : Vec d} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i, |u i| ≤ r) (i : Fin d) :
    |(L⁻¹ *ᵥ u) i| ≤ d * r / l := by
  have hl0 : 0 < l := by linarith
  have h1 := h (L⁻¹ *ᵥ u)
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL.det_pos.ne'), one_mulVec] at h1
  have h2 : vecNormSq u ≤ d * r ^ 2 := by
    unfold vecNormSq vecDot
    refine (Finset.sum_le_sum (g := fun _ => r ^ 2) fun j _ => ?_).trans_eq (by simp)
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
  have hd : (1 : ℝ) ≤ d := by
    exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, le_div_iff₀ (pow_pos hl0 2), mul_comm]
  refine (mul_le_mul_of_nonneg_left (sq_le_vecNormSq _ i) (sq_nonneg l)).trans
    ((h1.trans h2).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd two_ne_zero) (sq_nonneg r)

theorem abs_sampleKernel_sub_le {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {L : Mat d} (hL : L.PosDef)
    {l : ℝ} (hl : 1 ≤ l) (h : HasRadiusGE L l) {y x x' : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, |x i - x' i| ≤ r) :
    |sampleKernel χ L y x - sampleKernel χ L y x'| ≤ (d : ℝ) ^ 2 * r / (l * L.det) := by
  have hdet := hL.det_pos
  have hl0 : 0 < l := by linarith
  have hn : ‖L⁻¹ *ᵥ (y - x) - L⁻¹ *ᵥ (y - x')‖ ≤ d * r / l := by
    rw [← mulVec_sub, sub_sub_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine abs_inv_mulVec_le hL hl h hr (fun j => ?_) i
    rw [Pi.sub_apply, abs_sub_comm]
    exact hx j
  unfold sampleKernel
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hdet)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le_of_isKernel hχ _ _).trans
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg d))) (inv_pos.2 hdet).le).trans_eq ?_
  field_simp

/-! ## The cells near the ellipsoid -/

/-- The cells near the ellipsoid `y - L B(0, 1)`. -/
noncomputable def coverCells (L : Mat d) (y : Vec d) : Finset (Fin d → ℤ) :=
  {z ∈ Finset.Icc (fun i => ⌊y i - (1 + 2 * d) * ∑ j, |L i j|⌋)
      (fun i => ⌈y i + (1 + 2 * d) * ∑ j, |L i j|⌉) |
    ∀ i, |(L⁻¹ *ᵥ (y - intVec z)) i| ≤ 1 + 2 * d}

theorem mem_coverCells {L : Mat d} (hL : L.det ≠ 0) {y : Vec d} {z : Fin d → ℤ} :
    z ∈ coverCells L y ↔ ∀ i, |(L⁻¹ *ᵥ (y - intVec z)) i| ≤ 1 + 2 * d := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  have h1 : ∀ i, |y i - z i| ≤ (1 + 2 * d) * ∑ j, |L i j| := by
    intro i
    have e : y - intVec z = L *ᵥ (L⁻¹ *ᵥ (y - intVec z)) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL), one_mulVec]
    have e' : y i - z i = ∑ j, L i j * (L⁻¹ *ᵥ (y - intVec z)) j := congrFun e i
    rw [e', Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (h1 i)).2
    exact Int.floor_le_iff.2 (by linarith)
  · have := (abs_le.1 (h1 i)).1
    exact Int.le_ceil_iff.2 (by linarith)

theorem mem_coverCells_of_ne_zero {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {L : Mat d}
    (hL : L.PosDef) {l : ℝ} (hl : 1 ≤ l) (h : HasRadiusGE L l) {y x : Vec d} {z : Fin d → ℤ}
    (hk : sampleKernel χ L y x ≠ 0) (hx : ∀ i, |x i - z i| ≤ 2) : z ∈ coverCells L y := by
  refine (mem_coverCells hL.det_pos.ne').2 fun i => ?_
  have h1 := abs_lt_one_of_kernel hχ (right_ne_zero_of_mul hk) i
  have h2 := abs_inv_mulVec_le hL hl h (u := x - intVec z) zero_le_two (fun j => hx j) i
  have e : L⁻¹ *ᵥ (y - intVec z) = L⁻¹ *ᵥ (y - x) + L⁻¹ *ᵥ (x - intVec z) := by
    rw [← mulVec_add, sub_add_sub_cancel]
  rw [e, Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add h1.le (h2.trans ?_))
  rw [mul_comm]
  exact div_le_self (by positivity) hl

theorem openCell_eq_pi (z : Fin d → ℤ) :
    openCell z = Set.univ.pi fun i => Set.Ioo ((z i : ℝ) - 1 / 2) (z i + 1 / 2) := by
  ext x
  simp only [openCell, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo, abs_sub_lt_iff]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem volume_openCell (z : Fin d → ℤ) : volume (openCell z) = 1 := by
  rw [openCell_eq_pi, Real.volume_pi_Ioo]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [show ((z i : ℝ) + 1 / 2) - (z i - 1 / 2) = 1 by ring, ENNReal.ofReal_one]

theorem eq_of_mem_openCell {z w : Fin d → ℤ} {x : Vec d} (hz : x ∈ openCell z)
    (hw : x ∈ openCell w) : z = w := by
  funext i
  have h1 := abs_lt.1 (hz i)
  have h2 := abs_lt.1 (hw i)
  have h3 : ((z i - w i : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h4 : (-1 : ℝ) < ((z i - w i : ℤ) : ℝ) := by push_cast; linarith
  have h5 : z i - w i < 1 := by exact_mod_cast h3
  have h6 : -1 < z i - w i := by exact_mod_cast h4
  omega

theorem card_coverCells_le {L : Mat d} (hL : L.PosDef) {l : ℝ} (hl : 1 ≤ l)
    (h : HasRadiusGE L l) (y : Vec d) :
    ((coverCells L y).card : ℝ) ≤ (2 * (1 + 3 * d)) ^ d * L.det := by
  have hdet := hL.det_pos
  set M : ℝ := 1 + 3 * d with hM
  have hM0 : 0 ≤ M := by positivity
  set box : Set (Vec d) := Set.Icc (fun _ => -M) (fun _ => M) with hbox
  have hsub : ⋃ z ∈ coverCells L y, openCell z ⊆
      (fun x => y - x) ⁻¹' (Matrix.toLin' L⁻¹ ⁻¹' box) := by
    refine Set.iUnion₂_subset fun z hz x hx => ?_
    have h1 := (mem_coverCells hdet.ne').1 hz
    have h2 : ∀ i, |(L⁻¹ *ᵥ (y - x)) i| ≤ M := by
      intro i
      have h3 := abs_inv_mulVec_le hL hl h (u := intVec z - x) zero_le_one
        (fun j => by
          rw [Pi.sub_apply, abs_sub_comm]
          exact (hx j).le.trans (by norm_num)) i
      have e : L⁻¹ *ᵥ (y - x) = L⁻¹ *ᵥ (y - intVec z) + L⁻¹ *ᵥ (intVec z - x) := by
        rw [← mulVec_add, sub_add_sub_cancel]
      rw [e, Pi.add_apply]
      refine (abs_add_le _ _).trans ((add_le_add (h1 i) (h3.trans ?_)).trans_eq
        (show (1 : ℝ) + 2 * d + d = M by rw [hM]; ring))
      rw [mul_one]
      exact div_le_self (Nat.cast_nonneg _) hl
    exact ⟨fun i => (abs_le.1 (h2 i)).1, fun i => (abs_le.1 (h2 i)).2⟩
  have hvol : volume ((fun x => y - x) ⁻¹' (Matrix.toLin' L⁻¹ ⁻¹' box)) =
      ENNReal.ofReal ((2 * M) ^ d * L.det) := by
    have hm : MeasurableSet (Matrix.toLin' L⁻¹ ⁻¹' box) :=
      (Matrix.toLin' L⁻¹).continuous_of_finiteDimensional.measurable measurableSet_Icc
    rw [(Measure.measurePreserving_sub_left volume y).measure_preimage hm.nullMeasurableSet]
    have hdi : LinearMap.det (Matrix.toLin' L⁻¹) = L.det⁻¹ := by
      rw [LinearMap.det_toLin', det_nonsing_inv, Ring.inverse_eq_inv']
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hdi]; exact inv_ne_zero hdet.ne'),
      hdi, inv_inv, abs_of_pos hdet, hbox, Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hdet.le, mul_comm]
  have hunion : volume (⋃ z ∈ coverCells L y, openCell z) = (coverCells L y).card := by
    rw [measure_biUnion_finset]
    · simp [volume_openCell]
    · intro z _ w _ hzw
      exact Set.disjoint_left.2 fun x hz hw => hzw (eq_of_mem_openCell hz hw)
    · exact fun z _ => (isOpen_openCell z).measurableSet
  have := (measure_mono (μ := volume) hsub)
  rw [hunion, hvol, ← ENNReal.ofReal_natCast] at this
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hdet.le)).1 this

/-! ## The means on the faces -/

/-- The mean of the corner values on the positive face `e_j` of the cell `z`. -/
noncomputable def cornerFace (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (j : Fin d) : ℝ :=
  (1 / 2) ^ (d - 1) * ∑ q ∈ corners z with q j = z j + 1, f q

theorem cornerFace_sub_single (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (j : Fin d) :
    cornerFace f (z - Pi.single j 1) j =
      (1 / 2) ^ (d - 1) * ∑ q ∈ corners z with ¬ q j = z j + 1, f q := by
  unfold cornerFace
  refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
  ext q
  have hj : (z - Pi.single j 1 : Fin d → ℤ) j = z j - 1 := by simp
  have hi : ∀ i, i ≠ j → (z - Pi.single j 1 : Fin d → ℤ) i = z i := fun i h => by
    simp [h]
  simp only [Finset.mem_filter, mem_corners]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hj] at h2
    refine ⟨fun i => ?_, by omega⟩
    by_cases h : i = j
    · subst h; omega
    · rw [← hi i h]; exact h1 i
  · rintro ⟨h1, h2⟩
    have h3 : q j = z j := (h1 j).resolve_right h2
    refine ⟨fun i => ?_, by rw [hj]; omega⟩
    by_cases h : i = j
    · subst h; rw [hj]; omega
    · rw [hi i h]; exact h1 i

theorem cellPoly_center (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (j : Fin d) :
    cellPoly z f (intVec z) = (cornerFace f z j + cornerFace f (z - Pi.single j 1) j) / 2 := by
  have h : ∀ q, cellWeight z q (intVec z) = (1 / 2) ^ d := fun q => by
    simp [cellWeight, intVec]
  have hd : d - 1 + 1 = d := by have := j.isLt; omega
  have hp : (1 / 2 : ℝ) ^ d = (1 / 2) ^ (d - 1) / 2 := by
    conv_lhs => rw [← hd]
    rw [pow_succ]
    ring
  rw [cornerFace_sub_single, cornerFace, cellPoly]
  simp only [h, ← Finset.mul_sum, ← mul_add,
    Finset.sum_filter_add_sum_filter_not (corners z) fun q => q j = z j + 1]
  rw [hp]
  ring

theorem integral_Ioo_affine (s c : ℝ) :
    ∫ t in Set.Ioo (c - 1 / 2) (c + 1 / 2), (1 / 2 + s * (t - c)) = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : IntervalIntegrable (fun t : ℝ => s * (t - c)) volume (c - 1 / 2) (c + 1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun t => t) c,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

theorem integral_cellWeightDeriv (z q : Fin d → ℤ) (j : Fin d) :
    ∫ x in openCell z, cellWeightDeriv z q j x = cornerSign z q j * (1 / 2) ^ (d - 1) := by
  set g : Fin d → ℝ → ℝ := fun i t =>
    if i = j then cornerSign z q j else 1 / 2 + cornerSign z q i * (t - z i) with hg
  have h : ∀ x : Vec d, cellWeightDeriv z q j x = ∏ i, g i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ j),
      cellWeightDeriv]
    congr 1
    · simp [hg]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [hg, Finset.ne_of_mem_erase hi]
  simp_rw [h]
  rw [openCell_eq_pi, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (𝕜 := ℝ),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp only [hg, ite_true, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      Real.volume_real_Ioo]
    rw [show ((z j : ℝ) + 1 / 2) - (z j - 1 / 2) = 1 by ring]
    simp
  · have h2 : ∀ i ∈ Finset.univ.erase j,
        ∫ t in Set.Ioo ((z i : ℝ) - 1 / 2) (z i + 1 / 2), g i t = 1 / 2 := by
      intro i hi
      simp only [hg, ite_eq_right (Finset.ne_of_mem_erase hi)]
      exact integral_Ioo_affine _ _
    rw [Finset.prod_congr rfl h2, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

theorem isFiniteMeasure_openCell (z : Fin d → ℤ) :
    IsFiniteMeasure (volume.restrict (openCell z)) :=
  isFiniteMeasure_restrict.2 (by rw [volume_openCell]; exact ENNReal.one_ne_top)

theorem gradField_eq_cellPoly (a : Vec d) (v : Contact d n → ℝ) {z : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ openCell z) (j : Fin d) :
    gradField a v x j =
      fderiv ℝ (cellPoly z (cornerValue (corrector a v))) x (Pi.single j 1) := by
  simp only [gradField, potential_eq]
  rw [(cornerInterp_eventuallyEq _ hx).fderiv_eq]

theorem integral_gradField_cell (a : Vec d) (v : Contact d n → ℝ) (z : Fin d → ℤ) (j : Fin d) :
    ∫ x in openCell z, gradField a v x j =
      cornerFace (cornerValue (corrector a v)) z j -
        cornerFace (cornerValue (corrector a v)) (z - Pi.single j 1) j := by
  set f := cornerValue (corrector a v) with hf
  have := isFiniteMeasure_openCell z
  have h : ∀ x ∈ openCell z, gradField a v x j =
      ∑ q ∈ corners z, cellWeightDeriv z q j x * f q := by
    intro x hx
    rw [gradField_eq_cellPoly a v hx, fderiv_cellPoly_apply]
  have hint : ∀ q, Integrable (fun x => cellWeightDeriv z q j x)
      (volume.restrict (openCell z)) := by
    intro q
    have hc : IsCompact (Set.univ.pi fun i => Set.Icc ((z i : ℝ) - 1 / 2) (z i + 1 / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine ((continuous_cellWeightDeriv z q j).continuousOn.integrableOn_compact hc).mono_set ?_
    rw [openCell_eq_pi]
    exact Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
  rw [setIntegral_congr_fun (isOpen_openCell z).measurableSet h,
    integral_finsetSum _ fun q _ => (hint q).mul_const (f q), cornerFace_sub_single, cornerFace,
    ← mul_sub, ← Finset.sum_filter_add_sum_filter_not (corners z) fun q => q j = z j + 1]
  simp only [integral_mul_const, integral_cellWeightDeriv]
  have h1 : ∑ q ∈ corners z with q j = z j + 1,
      cornerSign z q j * (1 / 2) ^ (d - 1) * f q =
      (1 / 2) ^ (d - 1) * ∑ q ∈ corners z with q j = z j + 1, f q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h2 := (Finset.mem_filter.1 hq).2
    have h3 : cornerSign z q j = 1 := by
      simp only [cornerSign, h2]; push_cast; ring
    rw [h3, one_mul]
  have h4 : ∑ q ∈ corners z with ¬ q j = z j + 1,
      cornerSign z q j * (1 / 2) ^ (d - 1) * f q =
      -((1 / 2) ^ (d - 1) * ∑ q ∈ corners z with ¬ q j = z j + 1, f q) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hq
    have h7 : q j = z j := ((mem_corners.1 h5) j).resolve_right h6
    have h3 : cornerSign z q j = -1 := by
      simp only [cornerSign, h7]; ring
    rw [h3]; ring
  rw [h1, h4, ← sub_eq_add_neg, mul_sub]

/-- The mean on the positive face `e_j` of the cell `z` of a function on the contacts. -/
noncomputable def areaFace (φ : Contact d n → ℝ) (z : Fin d → ℤ) (j : Fin d) : ℝ :=
  ∑ a : Terminal d n, if a.dir = j ∧ a.positive = true then contactArea d n * φ (glue z a) else 0

/-- The two faces orthogonal to `e_j` have the area one each. -/
theorem sum_face_area (j : Fin d) :
    ∑ a : Terminal d n, (if a.dir = j ∧ a.positive = true then contactArea d n else 0) = 1 := by
  have hop : Function.Involutive (Terminal.opposite : Terminal d n → Terminal d n) :=
    Terminal.opposite_opposite
  have htot : ∑ a : Terminal d n, (if a.dir = j then contactArea d n else 0) = 2 := by
    have h := congrFun (FieldFlux.cellMoment_flatCurrent (n := n) (Pi.single j (1 : ℝ))) j
    rw [Pi.single_eq_same] at h
    have e : ∀ a : Terminal d n, (if a.dir = j then contactArea d n else 0) =
        2 * (a.point j * flatCurrent (Pi.single j (1 : ℝ)) a) := by
      intro a
      have h1 : vecDot (Pi.single j (1 : ℝ)) a.normal = a.normal j := by
        simp [vecDot, Pi.single_apply]
      rw [flatCurrent, h1]
      by_cases hj : a.dir = j
      · subst hj
        have h2 : a.point a.dir = a.sign / 2 := by simp [Terminal.point]
        have h3 : a.normal a.dir = a.sign := by simp [Terminal.normal]
        rw [ite_eq_left rfl, h2, h3]
        unfold Terminal.sign
        split <;> ring
      · rw [ite_eq_right hj]
        have h3 : a.normal j = 0 := by simp [Terminal.normal, Ne.symm hj]
        rw [h3]; ring
    simp only [e, ← Finset.mul_sum]
    rw [show ∑ a : Terminal d n, a.point j * flatCurrent (Pi.single j (1 : ℝ)) a = 1 from h]
    ring
  have hsw : ∑ a : Terminal d n, (if a.dir = j ∧ a.positive = true then contactArea d n else 0) =
      ∑ a : Terminal d n, (if a.dir = j ∧ a.positive = false then contactArea d n else 0) := by
    refine (Equiv.sum_comp hop.toPerm _).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    obtain ⟨i, p, s⟩ := a
    cases p <;> simp [Terminal.opposite]
  have hadd : ∑ a : Terminal d n, (if a.dir = j then contactArea d n else 0) =
      ∑ a : Terminal d n, (if a.dir = j ∧ a.positive = true then contactArea d n else 0) +
      ∑ a : Terminal d n, (if a.dir = j ∧ a.positive = false then contactArea d n else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases a.positive <;> simp
  rw [← hsw, htot] at hadd
  linarith

theorem sum_area_normal_point (a : Vec d) (j : Fin d) :
    ∑ i : Terminal d n, contactArea d n * i.normal j * vecDot a i.point = a j := by
  have h1 : ∀ i : Terminal d n, contactArea d n * i.normal j =
      flatCurrent (Pi.single j (1 : ℝ)) i := fun i => by
    have : vecDot (Pi.single j (1 : ℝ)) i.normal = i.normal j := by
      simp [vecDot, Pi.single_apply]
    rw [flatCurrent, this]
  have h2 : ∀ k : Fin d, ∑ i : Terminal d n,
      i.point k * flatCurrent (Pi.single j (1 : ℝ)) i = (Pi.single j (1 : ℝ) : Vec d) k :=
    fun k => congrFun (FieldFlux.cellMoment_flatCurrent (n := n) (Pi.single j (1 : ℝ))) k
  simp only [h1, vecDot, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h3 : ∀ k : Fin d, ∑ i : Terminal d n,
      flatCurrent (Pi.single j (1 : ℝ)) i * (a k * i.point k) =
      a k * (Pi.single j (1 : ℝ) : Vec d) k := fun k => by
    rw [← h2 k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h3, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem sum_area_normal (j : Fin d) :
    ∑ i : Terminal d n, contactArea d n * i.normal j = 0 := by
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (isZeroTotal_flatCurrent (n := n) (Pi.single j (1 : ℝ)))
  have : vecDot (Pi.single j (1 : ℝ)) i.normal = i.normal j := by
    simp [vecDot, Pi.single_apply]
  rw [flatCurrent, this]

/-- `g_{C_z}(v) - a` is the difference of the means of the corrector on two faces. -/
theorem cellSlope_sub_eq (a : Vec d) (v : Contact d n → ℝ) (z : Fin d → ℤ) (j : Fin d) :
    cellSlope (cellVolt v z) j - a j =
      areaFace (corrector a v) z j - areaFace (corrector a v) (z - Pi.single j 1) j := by
  set φ := corrector a v with hφ
  have h1 : cellSlope (cellVolt v z) j - a j =
      ∑ i : Terminal d n, contactArea d n * i.normal j * φ (glue z i) := by
    have e : ∀ i : Terminal d n, contactArea d n * i.normal j * φ (glue z i) =
        contactArea d n * i.normal j * v (glue z i) -
          (vecDot a (intVec z) * (contactArea d n * i.normal j) +
            contactArea d n * i.normal j * vecDot a i.point) := by
      intro i
      have h2 : vecDot a (glue z i).point = vecDot a (intVec z) + vecDot a i.point := by
        rw [glue_point]
        simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      simp only [hφ, corrector, h2]
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, sum_area_normal, sum_area_normal_point, mul_zero, zero_add]
    rfl
  have hop : Function.Involutive (Terminal.opposite : Terminal d n → Terminal d n) :=
    Terminal.opposite_opposite
  have h3 : areaFace φ (z - Pi.single j 1) j = ∑ i : Terminal d n,
      if i.dir = j ∧ i.positive = false then contactArea d n * φ (glue z i) else 0 := by
    refine (Equiv.sum_comp hop.toPerm _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨k, p, s⟩ := i
    cases p
    · by_cases hk : k = j
      · subst hk
        simp [Terminal.opposite, glue]
      · simp [Terminal.opposite, hk]
    · simp [Terminal.opposite]
  rw [h1, h3, areaFace, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hj : i.dir = j
  · have h4 : i.normal j = i.sign := by
      rw [← hj]; simp [Terminal.normal]
    rw [h4]
    unfold Terminal.sign
    cases hp : i.positive <;> simp [hj]
  · have h4 : i.normal j = 0 := by simp [Terminal.normal, Ne.symm hj]
    simp [hj, h4]

theorem abs_areaFace_sub_le (φ : Contact d n → ℝ) (z : Fin d → ℤ) (j : Fin d) (κ : ℝ) {B : ℝ}
    (hB : areaNormSq (fun i : Terminal d n => φ (glue z i) - κ) ≤ B) :
    |areaFace φ z j - κ| ≤ √B := by
  set F : Terminal d n → ℝ := fun i =>
    if i.dir = j ∧ i.positive = true then contactArea d n else 0 with hF
  have h1 : areaFace φ z j - κ = ∑ i, F i * (φ (glue z i) - κ) := by
    have e : ∀ i, F i * (φ (glue z i) - κ) =
        (if i.dir = j ∧ i.positive = true then contactArea d n * φ (glue z i) else 0) -
          F i * κ := by
      intro i
      simp only [hF]
      split <;> ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ i, F i = 1 from sum_face_area j, one_mul]
    rfl
  have hω := (contactArea_pos d n).le
  have hF0 : ∀ i, 0 ≤ F i := fun i => by
    simp only [hF]; split <;> [exact hω; exact le_rfl]
  have h2 : (∑ i, F i * (φ (glue z i) - κ)) ^ 2 ≤
      (∑ i, F i) * ∑ i, F i * (φ (glue z i) - κ) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hF0 i)
      (fun i _ => mul_nonneg (hF0 i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  rw [show ∑ i, F i = 1 from sum_face_area j, one_mul] at h2
  have h3 : ∑ i, F i * (φ (glue z i) - κ) ^ 2 ≤ B := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hB
    rw [Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [hF]; split <;> [exact le_rfl; exact hω]
  rw [h1]
  exact Real.abs_le_sqrt (h2.trans h3)

/-! ## The errors -/

/-- The constant of one component. -/
noncomputable def compConst (d : ℕ) : ℝ := 4 * d ^ 2 * 3 ^ d

theorem measurable_gradField_apply (a : Vec d) (v : Contact d n → ℝ) (j : Fin d) :
    Measurable fun x => gradField a v x j :=
  measurable_fderiv_apply_const ℝ (potential a v) (Pi.single j 1)

section Errors

variable {χ : Vec d → ℝ} {L : Mat d} {l : ℝ} {y : Vec d} {B : (Fin d → ℤ) → ℝ}
  (hχ : IsKernel 2 χ) (hL : L.PosDef) (hl : 1 ≤ l) (hrad : HasRadiusGE L l)

include hχ hL hl hrad

theorem abs_gradError_le (a : Vec d) (v : Contact d n → ℝ)
    (hgrad : ∀ z ∈ coverCells L y, ∀ᵐ x ∂volume.restrict (openCell z),
      vecNormSq (gradField a v x) ≤ B z)
    (harea : ∀ z ∈ coverCells L y, areaNormSq (fun i : Terminal d n =>
      v (glue z i) - vecDot a (glue z i).point - potential a v (intVec z)) ≤ B z) (j : Fin d) :
    |(kernelMean χ L (gradField a v) y - ∑' z : Fin d → ℤ,
        sampleKernel χ L y (intVec z) • (cellSlope (cellVolt v z) - a)) j| ≤
      compConst d / (l * L.det) * ∑ z ∈ coverCells L y, √(B z) := by
  set Z := coverCells L y with hZ
  set k := sampleKernel χ L y with hk
  set f := cornerValue (corrector a v) with hf
  set e : Fin d → ℤ := Pi.single j 1 with he
  have hdet := hL.det_pos
  have hl0 : 0 < l := by linarith
  have hd1 : (1 : ℝ) ≤ d := by
    exact_mod_cast (show 1 ≤ d by have := j.isLt; omega)
  have hmem : ∀ {x : Vec d} {z : Fin d → ℤ}, k x ≠ 0 → (∀ i, |x i - z i| ≤ 2) → z ∈ Z :=
    fun h1 h2 => mem_coverCells_of_ne_zero hχ hL hl hrad h1 h2
  have hk0 : ∀ z ∉ Z, k (intVec z) = 0 := by
    intro z hz
    by_contra h
    exact hz (hmem h fun i => by simp [intVec])
  have hkc : Continuous k := by
    refine continuous_const.mul (hχ.contDiff.continuous.comp ?_)
    exact Continuous.matrix_mulVec continuous_const (continuous_const.sub continuous_id)
  have hkb : ∀ x, ‖k x‖ ≤ L.det⁻¹ := by
    intro x
    rw [hk, sampleKernel, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hdet)]
    exact mul_le_of_le_one_right (inv_pos.2 hdet).le (abs_le_one_of_isKernel hχ _)
  have hgj : ∀ z ∈ Z, ∀ᵐ x ∂volume.restrict (openCell z), ‖gradField a v x j‖ ≤ √(B z) := by
    intro z hz
    filter_upwards [hgrad z hz] with x hx
    exact Real.abs_le_sqrt ((sq_le_vecNormSq _ j).trans hx)
  have hfin := fun z : Fin d → ℤ => isFiniteMeasure_openCell z
  have hgi : ∀ z ∈ Z, Integrable (fun x => gradField a v x j)
      (volume.restrict (openCell z)) := fun z hz =>
    Integrable.mono' (integrable_const (√(B z)))
      (measurable_gradField_apply a v j).aestronglyMeasurable (hgj z hz)
  have hkgi : ∀ z ∈ Z, Integrable (fun x => k x * gradField a v x j)
      (volume.restrict (openCell z)) := fun z hz =>
    (hgi z hz).bdd_mul hkc.aestronglyMeasurable (Filter.Eventually.of_forall hkb)
  -- the mean is a sum over the cells
  have hdec : (fun x => k x * gradField a v x j) =ᵐ[volume] fun x =>
      ∑ z ∈ Z, (openCell z).indicator (fun x => k x * gradField a v x j) x := by
    filter_upwards [ae_mem_openCell (d := d)] with x hx
    set w : Fin d → ℤ := fun i => ⌊x i + 1 / 2⌋ with hw
    have h1 : ∀ z, z ≠ w → x ∉ openCell z := fun z hz h => hz (eq_of_mem_openCell h hx)
    by_cases h0 : k x = 0
    · simp [Set.indicator, h0]
    · have hwZ : w ∈ Z := hmem h0 fun i => (hx i).le.trans (by norm_num)
      rw [Finset.sum_eq_single_of_mem w hwZ fun z _ hz => Set.indicator_of_notMem (h1 z hz) _,
        Set.indicator_of_mem hx]
  have hind : ∀ z ∈ Z, Integrable
      ((openCell z).indicator fun x => k x * gradField a v x j) := fun z hz =>
    (integrable_indicator_iff (isOpen_openCell z).measurableSet).2 (hkgi z hz)
  have hcomp : ∀ i : Fin d, Integrable fun x => k x * gradField a v x i := by
    intro i
    have h1 : ∀ z ∈ Z, Integrable (fun x => k x * gradField a v x i)
        (volume.restrict (openCell z)) := by
      intro z hz
      refine Integrable.bdd_mul ?_ hkc.aestronglyMeasurable (Filter.Eventually.of_forall hkb)
      refine Integrable.mono' (integrable_const (√(B z)))
        (measurable_gradField_apply a v i).aestronglyMeasurable ?_
      filter_upwards [hgrad z hz] with x hx
      exact Real.abs_le_sqrt ((sq_le_vecNormSq _ i).trans hx)
    refine (integrable_finsetSum Z fun z hz =>
      (integrable_indicator_iff (isOpen_openCell z).measurableSet).2 (h1 z hz)).congr ?_
    filter_upwards [ae_mem_openCell (d := d)] with x hx
    set w : Fin d → ℤ := fun i => ⌊x i + 1 / 2⌋ with hw
    have h2 : ∀ z, z ≠ w → x ∉ openCell z := fun z hz h => hz (eq_of_mem_openCell h hx)
    by_cases h0 : k x = 0
    · simp [Set.indicator, h0]
    · have hwZ : w ∈ Z := hmem h0 fun i => (hx i).le.trans (by norm_num)
      rw [Finset.sum_eq_single_of_mem w hwZ fun z _ hz => Set.indicator_of_notMem (h2 z hz) _,
        Set.indicator_of_mem hx]
  have hmean : (kernelMean χ L (gradField a v) y) j =
      ∑ z ∈ Z, ∫ x in openCell z, k x * gradField a v x j := by
    have h1 : (kernelMean χ L (gradField a v) y) j = ∫ x, k x * gradField a v x j := by
      unfold kernelMean
      rw [eval_integral]
      · rfl
      · exact hcomp
    rw [h1, integral_congr_ae hdec, integral_finsetSum _ hind]
    exact Finset.sum_congr rfl fun z _ => integral_indicator (isOpen_openCell z).measurableSet
  have hsum : (∑' z : Fin d → ℤ, k (intVec z) • (cellSlope (cellVolt v z) - a)) j =
      ∑ z ∈ Z, k (intVec z) * (cellSlope (cellVolt v z) j - a j) := by
    rw [tsum_eq_sum (s := Z) fun z hz => by rw [hk0 z hz, zero_smul], Finset.sum_apply]
    rfl
  -- the two parts
  set D : (Fin d → ℤ) → ℝ := fun z => ∫ x in openCell z, gradField a v x j with hD
  set ε : (Fin d → ℤ) → ℝ := fun z => cornerFace f z j - areaFace (corrector a v) z j with hε
  have hDf : ∀ z, D z = cornerFace f z j - cornerFace f (z - e) j := fun z =>
    integral_gradField_cell a v z j
  have hsplit : ∀ z ∈ Z, ∫ x in openCell z, k x * gradField a v x j =
      (∫ x in openCell z, (k x - k (intVec z)) * gradField a v x j) + k (intVec z) * D z := by
    intro z hz
    have h1 : Integrable (fun x => k (intVec z) * gradField a v x j)
        (volume.restrict (openCell z)) := (hgi z hz).const_mul _
    have h2 : (fun x => (k x - k (intVec z)) * gradField a v x j) =
        fun x => k x * gradField a v x j - k (intVec z) * gradField a v x j := by
      funext x; ring
    rw [h2, integral_sub (hkgi z hz) h1, integral_const_mul, hD]
    ring
  have hparts : ∑ z ∈ Z, k (intVec z) * (ε z - ε (z - e)) =
      ∑ z ∈ Z, (k (intVec z) - k (intVec (z + e))) * ε z := by
    have s1 : Summable fun z => k (intVec z) * ε z :=
      summable_of_ne_finset_zero (s := Z) fun z hz => by rw [hk0 z hz, zero_mul]
    have s2 : Summable fun z => k (intVec z) * ε (z - e) :=
      summable_of_ne_finset_zero (s := Z) fun z hz => by rw [hk0 z hz, zero_mul]
    have s3 : Summable fun z => k (intVec (z + e)) * ε z := by
      have := (Equiv.addRight e).summable_iff.2 s2
      simpa [Function.comp_def] using this
    have h1 : ∑' z, k (intVec z) * ε (z - e) = ∑' z, k (intVec (z + e)) * ε z := by
      rw [← (Equiv.addRight e).tsum_eq fun z => k (intVec z) * ε (z - e)]
      simp
    have h2 : ∀ z ∉ Z, (k (intVec z) - k (intVec (z + e))) * ε z = 0 := by
      intro z hz
      have h3 : k (intVec (z + e)) = 0 := by
        by_contra h
        refine hz (hmem h fun i => ?_)
        have h4 : intVec (z + e) i - (z i : ℝ) = (e i : ℝ) := by
          simp [intVec]
        rw [h4, he, Pi.single_apply]
        split <;> norm_num
      rw [hk0 z hz, h3, sub_self, zero_mul]
    calc ∑ z ∈ Z, k (intVec z) * (ε z - ε (z - e))
        = ∑' z, k (intVec z) * (ε z - ε (z - e)) :=
          (tsum_eq_sum fun z hz => by rw [hk0 z hz, zero_mul]).symm
      _ = ∑' z, k (intVec z) * ε z - ∑' z, k (intVec z) * ε (z - e) := by
          rw [← Summable.tsum_sub s1 s2]
          exact tsum_congr fun z => mul_sub _ _ _
      _ = ∑' z, (k (intVec z) - k (intVec (z + e))) * ε z := by
          rw [h1, ← Summable.tsum_sub s1 s3]
          exact tsum_congr fun z => (sub_mul _ _ _).symm
      _ = _ := tsum_eq_sum h2
  have herr : (kernelMean χ L (gradField a v) y - ∑' z : Fin d → ℤ,
        k (intVec z) • (cellSlope (cellVolt v z) - a)) j =
      ∑ z ∈ Z, (∫ x in openCell z, (k x - k (intVec z)) * gradField a v x j) +
        ∑ z ∈ Z, (k (intVec z) - k (intVec (z + e))) * ε z := by
    rw [Pi.sub_apply, hmean, hsum, ← hparts, Finset.sum_congr rfl hsplit,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : cellSlope (cellVolt v z) j - a j =
        areaFace (corrector a v) z j - areaFace (corrector a v) (z - e) j :=
      cellSlope_sub_eq a v z j
    have h2 : D z - (cellSlope (cellVolt v z) j - a j) = ε z - ε (z - e) := by
      rw [h1, hDf]
      simp only [hε]
      ring
    rw [← h2]
    ring
  -- the bounds
  have hDb : ∀ z ∈ Z, |D z| ≤ √(B z) := by
    intro z hz
    have := norm_integral_le_of_norm_le_const (hgj z hz)
    simpa [hD, Real.norm_eq_abs, measureReal_def, volume_openCell] using this
  have hεb : ∀ z ∈ Z, |ε z| ≤ 3 / 2 * √(B z) := by
    intro z hz
    have hc : potential a v (intVec z) = (cornerFace f z j + cornerFace f (z - e) j) / 2 := by
      have h0 : intVec z - intVec z ∈ closedCell d := fun i => by simp
      rw [potential_eq, cornerInterp_eq_cellPoly _ h0, ← hf, cellPoly_center f z j]
    have h1 : ε z = D z / 2 - (areaFace (corrector a v) z j - potential a v (intVec z)) := by
      rw [hc, hDf]
      simp only [hε]
      ring
    have h2 := abs_areaFace_sub_le (corrector a v) z j (potential a v (intVec z)) (harea z hz)
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two]
    have := hDb z hz
    linarith
  have hb1 : ∀ z ∈ Z, |∫ x in openCell z, (k x - k (intVec z)) * gradField a v x j| ≤
      (d : ℝ) ^ 2 / (l * L.det) * √(B z) := by
    intro z hz
    have h1 : ∀ᵐ x ∂volume.restrict (openCell z),
        ‖(k x - k (intVec z)) * gradField a v x j‖ ≤ (d : ℝ) ^ 2 / (l * L.det) * √(B z) := by
      filter_upwards [hgj z hz, ae_restrict_mem (isOpen_openCell z).measurableSet] with x h2 h3
      rw [norm_mul]
      refine mul_le_mul ?_ h2 (norm_nonneg _) (by positivity)
      have := abs_sampleKernel_sub_le hχ hL hl hrad (y := y) (x := x) (x' := intVec z)
        zero_le_one (fun i => (h3 i).le.trans (by norm_num))
      rwa [mul_one] at this
    have := norm_integral_le_of_norm_le_const h1
    simpa [Real.norm_eq_abs, measureReal_def, volume_openCell] using this
  have hb2 : ∀ z ∈ Z, |(k (intVec z) - k (intVec (z + e))) * ε z| ≤
      (d : ℝ) ^ 2 / (l * L.det) * (3 / 2 * √(B z)) := by
    intro z hz
    rw [abs_mul]
    refine mul_le_mul ?_ (hεb z hz) (abs_nonneg _) (by positivity)
    have := abs_sampleKernel_sub_le hχ hL hl hrad (y := y) (x := intVec z) (x' := intVec (z + e))
      zero_le_one (fun i => by
        have h4 : intVec z i - intVec (z + e) i = -(e i : ℝ) := by
          simp [intVec]
        rw [h4, abs_neg, he, Pi.single_apply]
        split <;> norm_num)
    rwa [mul_one] at this
  rw [herr, Finset.mul_sum]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb1))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb2))).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have h4 : (d : ℝ) ^ 2 * (5 / 2) ≤ compConst d := by
    unfold compConst
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * d ^ 2 by positivity)
    nlinarith [sq_nonneg (d : ℝ)]
  have h6 : 0 ≤ √(B z) / (l * L.det) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h4 h6
  refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq ?_)) <;> ring

theorem abs_fluxError_le {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (hH : ∀ z, IsZeroTotal (H z))
    (hflux : ∀ z ∈ coverCells L y, ∀ x, vecNormSq (cellFlux ρ c (H z) z x) ≤ B z) (j : Fin d) :
    |(kernelMean χ L (fluxField ρ c H) y - ∑' z : Fin d → ℤ,
        sampleKernel χ L y (intVec z) • (cellMoment (H z) - c)) j| ≤
      compConst d / (l * L.det) * ∑ z ∈ coverCells L y, √(B z) := by
  set Z := coverCells L y with hZ
  set k := sampleKernel χ L y with hk
  have hdet := hL.det_pos
  have hl0 : 0 < l := by linarith
  have hmem : ∀ {x : Vec d} {z : Fin d → ℤ}, k x ≠ 0 → (∀ i, |x i - z i| ≤ 2) → z ∈ Z :=
    fun h1 h2 => mem_coverCells_of_ne_zero hχ hL hl hrad h1 h2
  have hk0 : ∀ z ∉ Z, k (intVec z) = 0 := by
    intro z hz
    by_contra h
    exact hz (hmem h fun i => by simp [intVec])
  have hkc : Continuous k := by
    refine continuous_const.mul (hχ.contDiff.continuous.comp ?_)
    exact Continuous.matrix_mulVec continuous_const (continuous_const.sub continuous_id)
  set J : (Fin d → ℤ) → Vec d → Vec d := fun z => cellFlux ρ c (H z) z with hJ
  have hJc : ∀ z, Continuous (J z) := fun z =>
    (FieldFlux.contDiff_cellFlux hρ.contDiff c (H z) z).continuous
  have hJs : ∀ z, HasCompactSupport (J z) := fun z =>
    FieldFlux.hasCompactSupport_cellFlux hρ c (H z) z
  set box : (Fin d → ℤ) → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Icc ((z i : ℝ) - 3 / 2) (z i + 3 / 2) with hbox
  have hboxm : ∀ {x z}, x ∈ box z ↔ ∀ i, |x i - z i| ≤ 3 / 2 := by
    intro x z
    simp only [hbox, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hfar : ∀ z x, x ∉ box z → J z x = 0 := by
    intro z x hx
    obtain ⟨i, hi⟩ := not_forall.1 (mt hboxm.2 hx)
    refine FieldFlux.cellFlux_eq_zero_of_far hρ c (H z) z fun y' hy' => ?_
    have h1 : 1 ≤ |(x - (intVec z + y')) i| := by
      have h2 : (x - (intVec z + y')) i = (x i - z i) - y' i := by
        simp [intVec]; ring
      have h3 := abs_sub_abs_le_abs_sub (x i - z i) (y' i)
      have h4 := hy' i
      rw [h2]
      linarith [not_le.1 hi]
    unfold eucDist
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow]
    refine le_trans ?_ (sq_le_vecNormSq _ i)
    rw [← sq_abs]
    exact one_le_pow₀ h1
  have hkJ : ∀ z i, Integrable fun x => k x * J z x i := by
    intro z i
    refine (hkc.mul ((continuous_apply i).comp (hJc z))).integrable_of_hasCompactSupport ?_
    exact ((hJs z).comp_left (g := fun w : Vec d => w i) rfl).mul_left
  have hJi : ∀ z i, Integrable fun x => J z x i := fun z i =>
    ((continuous_apply i).comp (hJc z)).integrable_of_hasCompactSupport
      ((hJs z).comp_left (g := fun w : Vec d => w i) rfl)
  have hdec : ∀ x, k x • fluxField ρ c H x = ∑ z ∈ Z, k x • J z x := by
    intro x
    by_cases h0 : k x = 0
    · simp [h0]
    · rw [← Finset.smul_sum, fluxField, tsum_eq_sum (s := Z) fun z hz => ?_]
      refine hfar z x fun h => hz (hmem h0 fun i => (hboxm.1 h i).trans (by norm_num))
  have hmean : (kernelMean χ L (fluxField ρ c H) y) j = ∑ z ∈ Z, ∫ x, k x * J z x j := by
    have h2 : ∀ x i, k x * fluxField ρ c H x i = ∑ z ∈ Z, k x * J z x i := by
      intro x i
      have := congrFun (hdec x) i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have h1 : (kernelMean χ L (fluxField ρ c H) y) j = ∫ x, ∑ z ∈ Z, k x * J z x j := by
      unfold kernelMean
      change (∫ x, k x • fluxField ρ c H x) j = _
      rw [eval_integral]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun x => h2 x j)
      · intro i
        change Integrable fun x => k x * fluxField ρ c H x i
        rw [funext fun x => h2 x i]
        exact integrable_finsetSum _ fun z _ => hkJ z i
    rw [h1, integral_finsetSum _ fun z _ => hkJ z j]
  have hsum : (∑' z : Fin d → ℤ, k (intVec z) • (cellMoment (H z) - c)) j =
      ∑ z ∈ Z, ∫ x, k (intVec z) * J z x j := by
    rw [tsum_eq_sum (s := Z) fun z hz => by rw [hk0 z hz, zero_smul], Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : (∫ x, J z x) j = ∫ x, J z x j := eval_integral (fun i => hJi z i) j
    rw [integral_const_mul, ← h1, hJ, FieldFlux.integral_cellFlux hρ c (hH z) z]
    rfl
  have herr : (kernelMean χ L (fluxField ρ c H) y - ∑' z : Fin d → ℤ,
        k (intVec z) • (cellMoment (H z) - c)) j =
      ∑ z ∈ Z, ∫ x, (k x - k (intVec z)) * J z x j := by
    rw [Pi.sub_apply, hmean, hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← integral_sub (hkJ z j) ((hJi z j).const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  have hb : ∀ z ∈ Z, |∫ x, (k x - k (intVec z)) * J z x j| ≤
      compConst d / (l * L.det) * √(B z) := by
    intro z hz
    have h0 : ∫ x, (k x - k (intVec z)) * J z x j =
        ∫ x in box z, (k x - k (intVec z)) * J z x j :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hfar z x hx, Pi.zero_apply, mul_zero]).symm
    have hvol : volume (box z) = ENNReal.ofReal (3 ^ d) := by
      simp only [hbox, volume_pi_pi, Real.volume_Icc]
      have : ∀ i : Fin d, ((z i : ℝ) + 3 / 2) - (z i - 3 / 2) = 3 := fun i => by ring
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by norm_num)]
    have h1 : ∀ x ∈ box z, ‖(k x - k (intVec z)) * J z x j‖ ≤
        (d : ℝ) ^ 2 * 2 / (l * L.det) * √(B z) := by
      intro x hx
      rw [norm_mul]
      refine mul_le_mul ?_ (Real.abs_le_sqrt ((sq_le_vecNormSq _ j).trans (hflux z hz x)))
        (norm_nonneg _) (by positivity)
      exact abs_sampleKernel_sub_le hχ hL hl hrad (y := y) (x := x) (x' := intVec z) zero_le_two
        (fun i => (hboxm.1 hx i).trans (by norm_num))
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := box z)
      (by rw [hvol]; exact ENNReal.ofReal_lt_top) h1
    rw [h0, ← Real.norm_eq_abs]
    refine h2.trans ?_
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
    have h4 : (d : ℝ) ^ 2 * 2 * 3 ^ d ≤ compConst d := by
      unfold compConst
      have h5 : 0 ≤ (d : ℝ) ^ 2 * 3 ^ d := by positivity
      linarith
    have h6 : 0 ≤ √(B z) / (l * L.det) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
    have h7 := mul_le_mul_of_nonneg_right h4 h6
    refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq ?_)) <;> ring
  rw [herr, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)

end Errors

/-- The constant of the sampling error. -/
noncomputable def sampleConst (d : ℕ) : ℝ := 2 * d * compConst d ^ 2 * (2 * (1 + 3 * d)) ^ d

theorem sampleConst_nonneg (d : ℕ) : 0 ≤ sampleConst d := by
  unfold sampleConst compConst
  positivity

/-- **C5 on one sample**: both errors are bounded by the mean of `B` over the cells near the
ellipsoid, divided by `l²`. -/
theorem sample_error_le {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {L : Mat d} (hL : L.PosDef) {l : ℝ}
    (hl : 1 ≤ l) (hrad : HasRadiusGE L l) (y : Vec d) {ρ : Vec d → ℝ} (hρ : IsBump ρ)
    (a c : Vec d) (v : Contact d n → ℝ) (H : (Fin d → ℤ) → Terminal d n → ℝ)
    (hH : ∀ z, IsZeroTotal (H z)) (B : (Fin d → ℤ) → ℝ) (hB0 : ∀ z, 0 ≤ B z)
    (hgrad : ∀ z ∈ coverCells L y, ∀ᵐ x ∂volume.restrict (openCell z),
      vecNormSq (gradField a v x) ≤ B z)
    (harea : ∀ z ∈ coverCells L y, areaNormSq (fun i : Terminal d n =>
      v (glue z i) - vecDot a (glue z i).point - potential a v (intVec z)) ≤ B z)
    (hflux : ∀ z ∈ coverCells L y, ∀ x, vecNormSq (cellFlux ρ c (H z) z x) ≤ B z) :
    vecNormSq (kernelMean χ L (gradField a v) y - ∑' z : Fin d → ℤ,
          sampleKernel χ L y (intVec z) • (cellSlope (cellVolt v z) - a)) +
        vecNormSq (kernelMean χ L (fluxField ρ c H) y - ∑' z : Fin d → ℤ,
          sampleKernel χ L y (intVec z) • (cellMoment (H z) - c)) ≤
      sampleConst d / (l ^ 2 * L.det) * ∑ z ∈ coverCells L y, B z := by
  have hdet := hL.det_pos
  have hl0 : 0 < l := by linarith
  set Z := coverCells L y with hZ
  have hS : (∑ z ∈ Z, √(B z)) ^ 2 ≤ (2 * (1 + 3 * d)) ^ d * L.det * ∑ z ∈ Z, B z := by
    refine (sq_sum_le_card_mul_sum_sq (s := Z) (f := fun z => √(B z))).trans ?_
    rw [Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hB0 z)]
    exact mul_le_mul_of_nonneg_right (card_coverCells_le hL hl hrad y)
      (Finset.sum_nonneg fun z _ => hB0 z)
  have h : ∀ w : Vec d, (∀ j, |w j| ≤ compConst d / (l * L.det) * ∑ z ∈ Z, √(B z)) →
      vecNormSq w ≤ d * (compConst d / (l * L.det) * ∑ z ∈ Z, √(B z)) ^ 2 := by
    intro w hw
    unfold vecNormSq vecDot
    refine (Finset.sum_le_sum
      (g := fun _ => (compConst d / (l * L.det) * ∑ z ∈ Z, √(B z)) ^ 2) fun j _ => ?_).trans_eq
      (by simp)
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw j) 2
  refine (add_le_add (h _ fun j => abs_gradError_le hχ hL hl hrad a v hgrad harea j)
    (h _ fun j => abs_fluxError_le hχ hL hl hrad hρ c H hH hflux j)).trans ?_
  have h0 : 0 ≤ 2 * (d : ℝ) * (compConst d / (l * L.det)) ^ 2 := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hS h0).trans (le_of_eq ?_))
  · ring
  · unfold sampleConst
    field_simp

end HDHC.CellSampling
