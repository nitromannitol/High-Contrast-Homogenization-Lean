module

public import HDHC.Proofs.Walk.InterpolationBounds.Facts
public import HDHC.Proofs.Compact.LocalMeasurement.Jet
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The multilinear polynomial of one cell

Helper of `LocalMeasurement.Stmt` (node C17a). On the closed cell `C_z` the interpolation from the
corner values is a polynomial of degree one in each coordinate. Its derivative at the center is its
mean over the cell and is given by the values at the midpoints of the squares of the faces.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC.K11

variable {d n : ℕ}

/-- The sign of the corner `q` of the cell `z` in the direction `i`. -/
def csign (z q : Fin d → ℤ) (i : Fin d) : ℝ := if q i = z i then -1 else 1

/-- The polynomial of the cell `z`, in the coordinates relative to its center. -/
noncomputable def cellPoly (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (u : Vec d) : ℝ :=
  ∑ q ∈ Finset.Icc z (z + 1), (∏ j, (1 / 2 + csign z q j * u j)) * f q

/-- Its derivative in the direction `i`. -/
noncomputable def cellPart (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) (u : Vec d) : ℝ :=
  ∑ q ∈ Finset.Icc z (z + 1),
    csign z q i * (∏ j ∈ Finset.univ.erase i, (1 / 2 + csign z q j * u j)) * f q

theorem cornerInterp_eq_cellPoly (f : (Fin d → ℤ) → ℝ) {z : Fin d → ℤ} {u : Vec d}
    (hu : u ∈ closedCell d) : cornerInterp f (intVec z + u) = cellPoly f z u := by
  have hy : intVec z + u - intVec z ∈ closedCell d := by rwa [add_sub_cancel_left]
  rw [Interp.cornerInterp_eq_sum f hy]
  refine Finset.sum_congr rfl fun q hq => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := Interp.mem_corners.1 hq j
  have h2 := abs_le.1 (hu j)
  unfold csign
  simp only [Pi.add_apply, intVec]
  split_ifs with h
  · rw [h, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · have h3 : q j = z j + 1 := by omega
    rw [h3]
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring

theorem cellPart_update (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) (u : Vec d) (s : ℝ) :
    cellPart f z i (u + s • Pi.single i 1) = cellPart f z i u := by
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [hji]

/-- The polynomial is affine in each coordinate. -/
theorem cellPoly_add_single (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) (u : Vec d)
    (s : ℝ) : cellPoly f z (u + s • Pi.single i 1) = cellPoly f z u + s * cellPart f z i u := by
  unfold cellPoly cellPart
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => 1 / 2 + csign z q j * u j) (Finset.mem_univ i)]
  have h : ∏ j ∈ Finset.univ.erase i, (1 / 2 + csign z q j * (u + s • Pi.single i 1 : Vec d) j) =
      ∏ j ∈ Finset.univ.erase i, (1 / 2 + csign z q j * u j) :=
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji]
  rw [h]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

theorem continuous_cellPoly (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) : Continuous (cellPoly f z) :=
  continuous_finsetSum _ fun _ _ => (continuous_finsetProd _ fun j _ =>
    continuous_const.add (continuous_const.mul (continuous_apply j))).mul continuous_const

theorem continuous_cellPart (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) :
    Continuous (cellPart f z i) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_finsetProd _ fun j _ =>
    continuous_const.add (continuous_const.mul (continuous_apply j)))).mul continuous_const

theorem cellPart_zero_eq (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) :
    cellPart f z i 0 =
      ∑ q ∈ Finset.Icc z (z + 1), csign z q i * (1 / 2) ^ (d - 1) * f q := by
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  simp [Finset.prod_const, Finset.card_erase_of_mem]

/-! ## The mean over the cell -/

theorem closedCell_eq_pi : closedCell d =
    Set.univ.pi fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
  ext u
  simp only [closedCell, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]

theorem isCompact_closedCell : IsCompact (closedCell d) := by
  rw [closedCell_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem volume_closedCell : volume (closedCell d) = 1 := by
  rw [closedCell_eq_pi, volume_pi_pi]
  norm_num [Real.volume_Icc]

theorem setIntegral_cellPart (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) :
    ∫ u in closedCell d, cellPart f z i u = cellPart f z i 0 := by
  rw [cellPart_zero_eq]
  unfold cellPart
  rw [integral_finsetSum]
  swap
  · intro q _
    refine ContinuousOn.integrableOn_compact isCompact_closedCell (Continuous.continuousOn ?_)
    exact (continuous_const.mul (continuous_finsetProd _ fun j _ =>
      continuous_const.add (continuous_const.mul (continuous_apply j)))).mul continuous_const
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_mul_const, integral_const_mul]
  congr 2
  set h : Fin d → ℝ → ℝ := fun j x => if j = i then 1 else 1 / 2 + csign z q j * x with hh
  have h1 : ∀ u : Vec d, ∏ j ∈ Finset.univ.erase i, (1 / 2 + csign z q j * u j) =
      ∏ j, h j (u j) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun j => h j (u j)) (Finset.mem_univ i)]
    simp only [hh, ite_true, one_mul]
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  simp only [h1]
  rw [closedCell_eq_pi, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  have h2 : ∀ j, ∫ x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), h j x = if j = i then 1 else 1 / 2 := by
    intro j
    simp only [hh]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    split_ifs
    · norm_num
    · have h3 : IntervalIntegrable (fun x : ℝ => csign z q j * x) volume (-(1 / 2)) (1 / 2) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const h3,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
  simp only [h2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, one_mul,
    Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-! ## The midpoints of the squares of a face -/

theorem sum_mesh (n : ℕ) : ∑ _k : Fin (3 ^ n), mesh n = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mesh]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem sum_mesh_mul_mid (n : ℕ) :
    ∑ k : Fin (3 ^ n), mesh n * (-(1 / 2) + ((k : ℕ) + 1 / 2) * mesh n) = 0 := by
  have h : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k : ℝ) + 1 / 2) = N ^ 2 / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [Fin.sum_univ_eq_sum_range (fun k => mesh n * (-(1 / 2) + ((k : ℕ) + 1 / 2) * mesh n)),
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mesh]
  push_cast
  field_simp
  ring

/-- The product weights over the squares of one face integrate a multilinear monomial exactly. -/
theorem sum_face_prod (i : Fin d) (p : Bool) (c : Fin d → ℝ) :
    ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n *
      ∏ j, (1 / 2 + c j * (⟨i, p, idx⟩ : Terminal d n).point j) =
      (1 / 2 + c i * (if p then 1 / 2 else -(1 / 2))) * (1 / 2) ^ (d - 1) := by
  have hcard : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  set g : {j : Fin d // j ≠ i} → Fin (3 ^ n) → ℝ := fun j k =>
    mesh n * (1 / 2 + c j.1 * (-(1 / 2) + ((k : ℕ) + 1 / 2) * mesh n)) with hg
  have h1 : ∀ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n *
      ∏ j, (1 / 2 + c j * (⟨i, p, idx⟩ : Terminal d n).point j) =
      (1 / 2 + c i * (if p then 1 / 2 else -(1 / 2))) * ∏ j, g j (idx j) := by
    intro idx
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h2 : (⟨i, p, idx⟩ : Terminal d n).point i = if p then 1 / 2 else -(1 / 2) := by
      cases p <;> simp [Terminal.point, Terminal.sign, neg_div]
    have h3 : ∏ j ∈ Finset.univ.erase i, (1 / 2 + c j * (⟨i, p, idx⟩ : Terminal d n).point j) =
        ∏ j : {j : Fin d // j ≠ i},
          (1 / 2 + c j.1 * (-(1 / 2) + ((idx j : ℕ) + 1 / 2) * mesh n)) := by
      rw [Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (fun x => by simp)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Terminal.point, dite_eq_right j.2]
    rw [h2, h3]
    simp only [hg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
      contactArea]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, ← Fintype.prod_sum g]
  congr 1
  have h4 : ∀ j, ∑ k, g j k = 1 / 2 := by
    intro j
    have h5 : ∀ k, g j k = mesh n * (1 / 2) +
        c j.1 * (mesh n * (-(1 / 2) + ((k : ℕ) + 1 / 2) * mesh n)) := fun k => by
      simp only [hg]; ring
    simp only [h5]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_mesh, sum_mesh_mul_mid]
    ring
  simp only [h4, Finset.prod_const, Finset.card_univ, hcard]

/-- The flux of the polynomial through the squares of the faces is its derivative at the center. -/
theorem sum_terminal_cellPoly (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) :
    ∑ a : Terminal d n, contactArea d n * cellPoly f z a.point * a.normal i =
      cellPart f z i 0 := by
  classical
  have h1 : ∑ a : Terminal d n, contactArea d n * cellPoly f z a.point * a.normal i =
      ∑ p : Bool, (if p then 1 else -1) * ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
        contactArea d n * cellPoly f z (⟨i, p, idx⟩ : Terminal d n).point := by
    have h2 : ∀ p : Bool, (if p then (1 : ℝ) else -1) *
        ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
          contactArea d n * cellPoly f z (⟨i, p, idx⟩ : Terminal d n).point =
        ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
          contactArea d n * cellPoly f z (⟨i, p, idx⟩ : Terminal d n).point *
            (⟨i, p, idx⟩ : Terminal d n).normal i := by
      intro p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [show (⟨i, p, idx⟩ : Terminal d n).normal i = if p then 1 else -1 by
        simp [Terminal.normal, Terminal.sign]]
      ring
    simp only [h2]
    set e : (Σ _p : Bool, ({j : Fin d // j ≠ i} → Fin (3 ^ n))) → Terminal d n :=
      fun x => ⟨i, x.1, x.2⟩ with he
    have hinj : Function.Injective e := by
      rintro ⟨p, s⟩ ⟨q, t⟩ h
      simp only [he, Terminal.mk.injEq, heq_eq_eq, true_and] at h
      rw [h.1, h.2]
    rw [← Fintype.sum_sigma (fun x : Σ _p : Bool, ({j : Fin d // j ≠ i} → Fin (3 ^ n)) =>
      contactArea d n * cellPoly f z (e x).point * (e x).normal i)]
    rw [← Finset.sum_image (f := fun a : Terminal d n =>
      contactArea d n * cellPoly f z a.point * a.normal i) hinj.injOn]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    have h3 : a.dir ≠ i := by
      intro h
      obtain ⟨j, p, s⟩ := a
      subst h
      exact ha (Finset.mem_image.2 ⟨⟨p, s⟩, Finset.mem_univ _, rfl⟩)
    rw [Terminal.normal, Pi.single_eq_of_ne h3.symm, mul_zero]
  have h4 : ∀ p : Bool, ∑ idx : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      contactArea d n * cellPoly f z (⟨i, p, idx⟩ : Terminal d n).point =
      ∑ q ∈ Finset.Icc z (z + 1),
        (1 / 2 + csign z q i * (if p then 1 / 2 else -(1 / 2))) * (1 / 2) ^ (d - 1) * f q := by
    intro p
    unfold cellPoly
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← sum_face_prod (n := n) i p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun idx _ => by ring
  rw [h1, cellPart_zero_eq]
  simp only [h4, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

end HDHC.K11
