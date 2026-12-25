module

public import HDHC.Defs.Walk.Environment
public import HDHC.Defs.Network.Facts
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt

/-!
# Positions of terminals, visited cells and boxes

Helpers of packet W7.
-/

public section

open Matrix

namespace HDHC.WalkW7

variable {d n : ℕ}

theorem norm_point_sub_cell_le (x : Contact d n) : ‖x.point - intVec x.1‖ ≤ 1 / 2 := by
  rw [Contact.point, add_sub_cancel_left, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  exact Terminal.point_mem (⟨x.2.1, true, x.2.2⟩ : Terminal d n) i

theorem norm_intVec_sub_le (a b : Fin d → ℤ) : ‖intVec a - intVec b‖ ≤ dist a b := by
  rw [pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  refine le_of_eq_of_le ?_ (dist_le_pi_dist a b i)
  rw [Pi.sub_apply, Real.norm_eq_abs, Int.dist_eq]
  rfl

theorem endpoint_mem_positions {ι V : Type*} (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint x l ∈ WalkPath.positions x l := by
  induction l generalizing x with
  | nil => simp [WalkPath.endpoint, WalkPath.positions]
  | cons s l ih =>
    rw [WalkPath.endpoint, WalkPath.positions, List.map_cons]
    exact List.mem_cons_of_mem _ (ih s.2)

theorem finite_visited {ι V I : Type*} (cell : V → I) (x : V) (l : List (WalkStep ι V)) :
    (WalkPath.visited cell x l).Finite := by
  classical
  refine ((WalkPath.positions x l).toFinset.finite_toSet.image cell).subset ?_
  rintro z ⟨y, hy, rfl⟩
  exact ⟨y, by simpa using hy, rfl⟩

/-- The end point is not farther than the diameter of the visited cells, up to one cell. -/
theorem norm_endpoint_sub_le {ι : Type*} (x : Contact d n) (l : List (WalkStep ι (Contact d n))) :
    ‖(WalkPath.endpoint x l).point - x.point‖ ≤
      Metric.diam (WalkPath.visited Prod.fst x l) + 1 := by
  set y := WalkPath.endpoint x l
  have h1 : dist y.1 x.1 ≤ Metric.diam (WalkPath.visited Prod.fst x l) :=
    Metric.dist_le_diam_of_mem (finite_visited Prod.fst x l).isBounded
      ⟨y, endpoint_mem_positions x l, rfl⟩ ⟨x, List.mem_cons_self, rfl⟩
  have h2 : y.point - x.point =
      (y.point - intVec y.1) - (x.point - intVec x.1) + (intVec y.1 - intVec x.1) := by
    abel
  have h3 := norm_point_sub_cell_le y
  have h4 := norm_point_sub_cell_le x
  have h5 := norm_intVec_sub_le y.1 x.1
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have h6 := norm_sub_le (y.point - intVec y.1) (x.point - intVec x.1)
  linarith

theorem abs_vecDot_le (p v : Vec d) : |vecDot p v| ≤ √(vecNormSq p) * (√d * ‖v‖) := by
  have h1 : vecDot p v ^ 2 ≤ vecNormSq p * ∑ i, v i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p v
    simpa only [vecDot, vecNormSq, sq] using this
  have h2 : ∑ i, v i ^ 2 ≤ d * ‖v‖ ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => ‖v‖ ^ 2) fun i _ => ?_).trans_eq (by simp)
    rw [← sq_abs, ← Real.norm_eq_abs]
    gcongr
    exact norm_le_pi_norm v i
  have h0 : 0 ≤ vecNormSq p := by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : √(vecNormSq p) * (√d * ‖v‖) = √(vecNormSq p * (d * ‖v‖ ^ 2)) := by
    rw [Real.sqrt_mul h0, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [h3]
  exact Real.abs_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 h0))

theorem card_latticeBox (r : ℕ) (z : Fin d → ℤ) : (latticeBox r z).card = (2 * r + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  refine (Finset.prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  omega

theorem mem_latticeBox {r : ℕ} {z w : Fin d → ℤ} :
    w ∈ latticeBox r z ↔ ∀ i, z i - r ≤ w i ∧ w i ≤ z i + r := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, forall_and]

theorem self_mem_latticeBox (r : ℕ) (z : Fin d → ℤ) : z ∈ latticeBox r z :=
  mem_latticeBox.2 fun i => by omega

theorem mem_latticeBox_trans {r r' : ℕ} {z z' w : Fin d → ℤ} (h : z' ∈ latticeBox r z)
    (h' : w ∈ latticeBox r' z') : w ∈ latticeBox (r' + r) z := by
  rw [mem_latticeBox] at h h' ⊢
  intro i
  have h1 := h i
  have h2 := h' i
  push_cast
  omega

/-- A terminal near the center of a cell belongs to a cell near it. -/
theorem mem_latticeBox_of_norm_le {r : ℕ} {z : Fin d → ℤ} {x : Contact d n}
    (h : ‖x.point - intVec z‖ < r) : x.1 ∈ latticeBox (r + d) z := by
  rw [mem_latticeBox]
  intro i
  have h1 : ‖intVec x.1 - intVec z‖ < r + 1 / 2 := by
    have h2 : intVec x.1 - intVec z = (x.point - intVec z) - (x.point - intVec x.1) := by abel
    rw [h2]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith [norm_point_sub_cell_le x]
  have h3 := (norm_le_pi_norm (intVec x.1 - intVec z) i).trans_lt h1
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h3
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun hd => by subst hd; exact i.elim0
  obtain ⟨h4, h5⟩ := h3
  simp only [intVec] at h4 h5
  have h6 : (x.1 i - z i : ℤ) < r + 1 := by
    have : ((x.1 i - z i : ℤ) : ℝ) < ((r + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h7 : -(r + 1 : ℤ) < x.1 i - z i := by
    have : ((-(r + 1) : ℤ) : ℝ) < ((x.1 i - z i : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  push_cast
  omega

end HDHC.WalkW7
