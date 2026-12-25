module

public import HDHC.Defs.Compact.Fields
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The multilinear interpolation, locally

Helpers for `FieldRegularity.Stmt` and the other statements on the two fields: near every point
`cornerInterp f` is a finite sum of products of Lipschitz weights; on the closed cell `C_z` it is
the polynomial `cellPoly z f`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace FieldInterp

variable {d n : ℕ}

/-- The weight of the corner `q`. -/
noncomputable def weight (q : Fin d → ℤ) (y : Vec d) : ℝ :=
  ∏ i, max 0 (1 - |y i - (q i - 1 / 2)|)

theorem cornerInterp_eq (f : (Fin d → ℤ) → ℝ) (y : Vec d) :
    cornerInterp f y = ∑' q, weight q y * f q := rfl

/-- The corners near `y₀`. -/
noncomputable def nearCorners (y₀ : Vec d) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i => ⌊y₀ i⌋ - 2) (fun i => ⌊y₀ i⌋ + 3)

theorem weight_eq_zero_of_notMem {y₀ y : Vec d} (hy : ∀ i, |y i - y₀ i| < 1) {q : Fin d → ℤ}
    (hq : q ∉ nearCorners y₀) : weight q y = 0 := by
  rw [nearCorners, Finset.mem_Icc, not_and_or, Pi.le_def, Pi.le_def] at hq
  have key : ∃ i, 1 ≤ |y i - (q i - 1 / 2)| := by
    have h1 : ∀ i, -1 < y i - y₀ i ∧ y i - y₀ i < 1 := fun i => abs_lt.1 (hy i)
    rcases hq with hq | hq
    · obtain ⟨i, hi⟩ := not_forall.1 hq
      refine ⟨i, ?_⟩
      have h2 : (q i : ℝ) ≤ ⌊y₀ i⌋ - 3 := by
        exact_mod_cast (show q i ≤ ⌊y₀ i⌋ - 3 by omega)
      have h3 := Int.floor_le (y₀ i)
      exact le_trans (by linarith [(h1 i).1]) (le_abs_self _)
    · obtain ⟨i, hi⟩ := not_forall.1 hq
      refine ⟨i, ?_⟩
      have h2 : (⌊y₀ i⌋ : ℝ) + 4 ≤ q i := by
        exact_mod_cast (show ⌊y₀ i⌋ + 4 ≤ q i by omega)
      have h3 := Int.lt_floor_add_one (y₀ i)
      exact le_trans (by linarith [(h1 i).2]) (neg_le_abs _)
  obtain ⟨i, hi⟩ := key
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left (by linarith))

theorem cornerInterp_eq_sum_near (f : (Fin d → ℤ) → ℝ) {y₀ y : Vec d}
    (hy : ∀ i, |y i - y₀ i| < 1) : cornerInterp f y = ∑ q ∈ nearCorners y₀, weight q y * f q := by
  rw [cornerInterp_eq]
  exact tsum_eq_sum fun q hq => by rw [weight_eq_zero_of_notMem hy hq, zero_mul]

theorem continuous_weight (q : Fin d → ℤ) : Continuous (weight q) := by
  unfold weight
  fun_prop

theorem locallyLipschitz_cornerInterp (f : (Fin d → ℤ) → ℝ) :
    LocallyLipschitz (cornerInterp f) := by
  intro y₀
  set s := nearCorners y₀ with hs
  set H : Vec d → (s → Fin d → ℝ) := fun y q i =>
    max 0 (1 - |y i - ((q : Fin d → ℤ) i - 1 / 2)|) with hH
  set G : (s → Fin d → ℝ) → ℝ := fun w => ∑ q : s, (∏ i, w q i) * f q with hG
  have hHl : LocallyLipschitz H := by
    have : LipschitzWith 1 H := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro q
      rw [dist_pi_le_iff dist_nonneg]
      intro i
      refine le_trans ?_ (dist_le_pi_dist y y' i)
      simp only [hH, Real.dist_eq]
      rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
      refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
      have := abs_abs_sub_abs_le_abs_sub (y' i - ((q : Fin d → ℤ) i - 1 / 2))
        (y i - ((q : Fin d → ℤ) i - 1 / 2))
      rw [show 1 - |y i - ((q : Fin d → ℤ) i - 1 / 2)| -
        (1 - |y' i - ((q : Fin d → ℤ) i - 1 / 2)|) =
        |y' i - ((q : Fin d → ℤ) i - 1 / 2)| - |y i - ((q : Fin d → ℤ) i - 1 / 2)| by ring]
      refine this.trans (le_of_eq ?_)
      rw [sub_sub_sub_cancel_right, abs_sub_comm]
    exact this.locallyLipschitz
  have hGl : LocallyLipschitz G := by
    have : ContDiff ℝ 1 G := by
      rw [hG]
      refine ContDiff.sum fun q _ => ContDiff.mul ?_ contDiff_const
      exact contDiff_prod fun i _ => (contDiff_apply_apply ℝ ℝ q i)
    exact this.locallyLipschitz
  have hcomp : LocallyLipschitz (G ∘ H) := hGl.comp hHl
  obtain ⟨K, t, ht, hL⟩ := hcomp y₀
  have hopen : {y : Vec d | ∀ i, |y i - y₀ i| < 1} ∈ nhds y₀ := by
    have : {y : Vec d | ∀ i, |y i - y₀ i| < 1} = ⋂ i, {y | |y i - y₀ i| < 1} := by
      ext y; simp
    rw [this]
    refine Filter.iInter_mem.2 fun i => ?_
    have : Continuous fun y : Vec d => |y i - y₀ i| := by fun_prop
    exact (isOpen_lt this continuous_const).mem_nhds (by simp)
  refine ⟨K, t ∩ {y | ∀ i, |y i - y₀ i| < 1}, Filter.inter_mem ht hopen, ?_⟩
  have heq : Set.EqOn (cornerInterp f) (G ∘ H) {y | ∀ i, |y i - y₀ i| < 1} := by
    intro y hy
    rw [cornerInterp_eq_sum_near f hy, ← hs, ← Finset.sum_coe_sort]
    rfl
  intro y hy y' hy'
  rw [heq hy.2, heq hy'.2]
  exact hL hy.1 hy'.1

/-! ## One cell -/

/-- The sign of the direction `i` for the corner `q` of the cell `z`. -/
def cornerSign (z q : Fin d → ℤ) (i : Fin d) : ℝ := 2 * ((q i : ℝ) - z i) - 1

/-- The weight of the corner `q` of the cell `z`, as a polynomial. -/
noncomputable def cellWeight (z q : Fin d → ℤ) (y : Vec d) : ℝ :=
  ∏ i, (1 / 2 + cornerSign z q i * (y i - z i))

/-- The corners of the cell `z`. -/
noncomputable def corners (z : Fin d → ℤ) : Finset (Fin d → ℤ) := Finset.Icc z (z + 1)

/-- The interpolation on the cell `z`, as a polynomial. -/
noncomputable def cellPoly (z : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) (y : Vec d) : ℝ :=
  ∑ q ∈ corners z, cellWeight z q y * f q

theorem mem_corners {z q : Fin d → ℤ} : q ∈ corners z ↔ ∀ i, q i = z i ∨ q i = z i + 1 := by
  simp only [corners, Finset.mem_Icc, Pi.le_def, Pi.add_apply, Pi.one_apply]
  constructor
  · intro h i
    have h1 := h.1 i
    have h2 := h.2 i
    omega
  · intro h
    exact ⟨fun i => by rcases h i with h | h <;> omega,
      fun i => by rcases h i with h | h <;> omega⟩

theorem cornerSign_of_mem {z q : Fin d → ℤ} (hq : q ∈ corners z) (i : Fin d) :
    cornerSign z q i = 1 ∨ cornerSign z q i = -1 := by
  rcases mem_corners.1 hq i with h | h
  · right; simp [cornerSign, h]
  · left; simp [cornerSign, h]; norm_num

theorem weight_eq_cellWeight {z q : Fin d → ℤ} (hq : q ∈ corners z) {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) : weight q y = cellWeight z q y := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := abs_le.1 (hy i)
  simp only [Pi.sub_apply, intVec] at h
  rcases mem_corners.1 hq i with hq | hq
  · have e : cornerSign z q i = -1 := by simp [cornerSign, hq]
    rw [e, hq, abs_of_nonneg (by linarith [h.1]), max_eq_right (by linarith [h.2])]
    ring
  · have e : cornerSign z q i = 1 := by simp [cornerSign, hq]; norm_num
    rw [e, hq, Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith [h.2]),
      max_eq_right (by linarith [h.1])]
    ring

theorem weight_eq_zero_of_notMem_corners {z q : Fin d → ℤ} (hq : q ∉ corners z) {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) : weight q y = 0 := by
  rw [mem_corners, not_forall] at hq
  obtain ⟨i, hi⟩ := hq
  have h := abs_le.1 (hy i)
  simp only [Pi.sub_apply, intVec] at h
  refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ?_)
  rcases (show q i ≤ z i - 1 ∨ z i + 2 ≤ q i by omega) with h1 | h1
  · have h2 : (q i : ℝ) ≤ z i - 1 := by exact_mod_cast h1
    have := le_abs_self (y i - ((q i : ℝ) - 1 / 2))
    linarith [h.1]
  · have h2 : (z i : ℝ) + 2 ≤ q i := by exact_mod_cast h1
    have := neg_le_abs (y i - ((q i : ℝ) - 1 / 2))
    linarith [h.2]

theorem cornerInterp_eq_cellPoly (f : (Fin d → ℤ) → ℝ) {z : Fin d → ℤ} {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) : cornerInterp f y = cellPoly z f y := by
  rw [cornerInterp_eq, cellPoly,
    tsum_eq_sum (s := corners z) fun q hq => by
      rw [weight_eq_zero_of_notMem_corners hq hy, zero_mul]]
  exact Finset.sum_congr rfl fun q hq => by rw [weight_eq_cellWeight hq hy]

/-- The open cell. -/
def openCell (z : Fin d → ℤ) : Set (Vec d) := {y | ∀ i, |y i - z i| < 1 / 2}

theorem isOpen_openCell (z : Fin d → ℤ) : IsOpen (openCell z) := by
  have : openCell z = ⋂ i, {y : Vec d | |y i - z i| < 1 / 2} := by
    ext y; simp [openCell]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  fun_prop

theorem sub_mem_closedCell_of_mem_openCell {z : Fin d → ℤ} {y : Vec d} (hy : y ∈ openCell z) :
    y - intVec z ∈ closedCell d := fun i => (hy i).le

theorem cornerInterp_eventuallyEq (f : (Fin d → ℤ) → ℝ) {z : Fin d → ℤ} {y : Vec d}
    (hy : y ∈ openCell z) : cornerInterp f =ᶠ[nhds y] cellPoly z f :=
  Filter.eventuallyEq_of_mem ((isOpen_openCell z).mem_nhds hy) fun _ h =>
    cornerInterp_eq_cellPoly f (sub_mem_closedCell_of_mem_openCell h)

/-- Almost every point lies in an open cell. -/
theorem ae_mem_openCell :
    ∀ᵐ y : Vec d, y ∈ openCell fun i => ⌊y i + 1 / 2⌋ := by
  have h : ∀ᵐ y : Vec d, ∀ (i : Fin d) (m : ℤ), y i ≠ m - 1 / 2 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i ((m : ℝ) - 1 / 2)
  filter_upwards [h] with y hy
  intro i
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  have h3 : (⌊y i + 1 / 2⌋ : ℝ) - 1 / 2 ≠ y i := fun h => hy i _ h.symm
  have h4 : (⌊y i + 1 / 2⌋ : ℝ) - 1 / 2 < y i := lt_of_le_of_ne (by linarith) h3
  rw [abs_lt]
  constructor <;> linarith

theorem sum_corners_prod (z : Fin d → ℤ) (g : Fin d → ℤ → ℝ) :
    ∑ q ∈ corners z, ∏ i, g i (q i) = ∏ i, (g i (z i) + g i (z i + 1)) := by
  have e : corners z = Fintype.piFinset fun i => ({z i, z i + 1} : Finset ℤ) := by
    ext q
    simp [mem_corners, Fintype.mem_piFinset]
  rw [e, ← Finset.prod_univ_sum (fun i => ({z i, z i + 1} : Finset ℤ)) fun i k => g i k]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_pair (by omega)]

theorem sum_cellWeight (z : Fin d → ℤ) (y : Vec d) : ∑ q ∈ corners z, cellWeight z q y = 1 := by
  have h := sum_corners_prod z fun i k => 1 / 2 + (2 * ((k : ℝ) - z i) - 1) * (y i - z i)
  simp only [cellWeight, cornerSign]
  rw [h]
  refine Finset.prod_eq_one fun i _ => ?_
  push_cast
  ring

/-- The partial derivative of the weight of a corner. -/
noncomputable def cellWeightDeriv (z q : Fin d → ℤ) (j : Fin d) (y : Vec d) : ℝ :=
  cornerSign z q j * ∏ i ∈ Finset.univ.erase j, (1 / 2 + cornerSign z q i * (y i - z i))

theorem hasFDerivAt_cellWeight (z q : Fin d → ℤ) (y : Vec d) :
    HasFDerivAt (cellWeight z q)
      (∑ j, cellWeightDeriv z q j y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) y := by
  have h : ∀ i : Fin d, HasFDerivAt (fun y : Vec d => 1 / 2 + cornerSign z q i * (y i - z i))
      (cornerSign z q i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) y := by
    intro i
    exact (((hasFDerivAt_apply (𝕜 := ℝ) i y).sub_const (z i : ℝ)).const_mul
      (cornerSign z q i)).const_add (1 / 2)
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h i
  refine hp.congr_fderiv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellWeightDeriv, smul_smul, mul_comm]

theorem differentiable_cellPoly (z : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) :
    Differentiable ℝ (cellPoly z f) := by
  intro y
  unfold cellPoly
  exact DifferentiableAt.fun_sum fun q _ =>
    ((hasFDerivAt_cellWeight z q y).differentiableAt.mul_const _)

theorem fderiv_cellPoly_apply (z : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) (y : Vec d) (j : Fin d) :
    fderiv ℝ (cellPoly z f) y (Pi.single j 1) =
      ∑ q ∈ corners z, cellWeightDeriv z q j y * f q := by
  have h : HasFDerivAt (cellPoly z f) (∑ q ∈ corners z, f q •
      ∑ k, cellWeightDeriv z q k y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) y := by
    have := HasFDerivAt.fun_sum (u := corners z) fun q _ =>
      (hasFDerivAt_cellWeight z q y).mul_const (f q)
    exact this
  rw [h.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [_root_.smul_apply, _root_.sum_apply,
    Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hk
    simp [hk]
  · simp

theorem continuous_cellWeightDeriv (z q : Fin d → ℤ) (j : Fin d) :
    Continuous (cellWeightDeriv z q j) := by
  unfold cellWeightDeriv
  fun_prop

theorem sum_cellWeightDeriv (z : Fin d → ℤ) (j : Fin d) (y : Vec d) :
    ∑ q ∈ corners z, cellWeightDeriv z q j y = 0 := by
  have h : cellPoly z (fun _ => 1) = fun _ => (1 : ℝ) := by
    funext w
    simp only [cellPoly, mul_one, sum_cellWeight]
  have := fderiv_cellPoly_apply z (fun _ => 1) y j
  rw [h] at this
  simpa using this.symm

end FieldInterp

end HDHC
