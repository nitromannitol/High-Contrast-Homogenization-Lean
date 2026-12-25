module

public import HDHC.Defs.Walk.Observation
public import HDHC.Defs.Network.Facts
public import Mathlib.Data.Pi.Interval

/-!
# The multilinear interpolation from the corner values

Helpers for node (6.8) and D6.3. On the closed cell `C_z` the function `cornerInterp f` is a convex
combination of the values of `f` at the corners `q ∈ [z, z + 1]`. From this: affine reproduction,
the maximum principle and a Lipschitz bound.
-/

@[expose] public section

open Matrix

namespace HDHC.Interp

variable {d n : ℕ}

/-- The weight of the corner `q` at the point `y`. -/
noncomputable def weight (y : Vec d) (q : Fin d → ℤ) : ℝ :=
  ∏ i, max 0 (1 - |y i - (q i - 1 / 2)|)

theorem cornerInterp_eq_tsum (f : (Fin d → ℤ) → ℝ) (y : Vec d) :
    cornerInterp f y = ∑' q, weight y q * f q := rfl

theorem weight_nonneg (y : Vec d) (q : Fin d → ℤ) : 0 ≤ weight y q :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

private theorem hat_le_one (s : ℝ) : max 0 (1 - |s|) ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem weight_le_one (y : Vec d) (q : Fin d → ℤ) : weight y q ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_max_left _ _) fun _ _ => hat_le_one _

/-- The closed cell of `z` contains `y`. -/
theorem exists_mem_closedCell (y : Vec d) : ∃ z : Fin d → ℤ, y - intVec z ∈ closedCell d := by
  refine ⟨fun i => ⌊y i + 1 / 2⌋, fun i => ?_⟩
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  rw [abs_le]
  simp only [Pi.sub_apply, intVec]
  constructor <;> linarith

/-- Only the corners of the cell `C_z` carry weight at a point of its closure. -/
theorem weight_eq_zero {y : Vec d} {z q : Fin d → ℤ} (hy : y - intVec z ∈ closedCell d)
    (hq : q ∉ Finset.Icc z (z + 1)) : weight y q = 0 := by
  have h : ∃ i, q i < z i ∨ z i + 1 < q i := by
    by_contra hc
    push Not at hc
    exact hq (Finset.mem_Icc.2 ⟨fun i => (hc i).1, fun i => (hc i).2⟩)
  obtain ⟨i, hi⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ?_)
  have h1 := abs_le.1 (hy i)
  simp only [Pi.sub_apply, intVec] at h1
  rw [sub_nonpos]
  rcases hi with hi | hi
  · have : (q i : ℝ) ≤ z i - 1 := by exact_mod_cast Int.le_sub_one_of_lt hi
    exact le_trans (by linarith) (le_abs_self _)
  · have : (z i : ℝ) + 2 ≤ q i := by exact_mod_cast (show z i + 2 ≤ q i by omega)
    exact le_trans (by linarith) (neg_le_abs _)

theorem cornerInterp_eq_sum (f : (Fin d → ℤ) → ℝ) {y : Vec d} {z : Fin d → ℤ}
    (hy : y - intVec z ∈ closedCell d) :
    cornerInterp f y = ∑ q ∈ Finset.Icc z (z + 1), weight y q * f q := by
  rw [cornerInterp_eq_tsum]
  exact tsum_eq_sum fun q hq => by rw [weight_eq_zero hy hq, zero_mul]

private theorem sum_hat {t : ℝ} {k : ℤ} (h : |t - k| ≤ 1 / 2) (g : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc k (k + 1), max 0 (1 - |t - (m - 1 / 2)|) * g m =
      (1 / 2 - (t - k)) * g k + (t - k + 1 / 2) * g (k + 1) := by
  have h1 := abs_le.1 h
  have hI : Finset.Icc k (k + 1) = {k, k + 1} := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hI, Finset.sum_pair (by omega)]
  have e1 : max 0 (1 - |t - ((k : ℝ) - 1 / 2)|) = 1 / 2 - (t - k) := by
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have e2 : max 0 (1 - |t - (((k + 1 : ℤ) : ℝ) - 1 / 2)|) = t - k + 1 / 2 := by
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  rw [e1, e2]

/-- The sum over the corners of a product factorizes. -/
private theorem sum_weight_mul {y : Vec d} {z : Fin d → ℤ} (g : Fin d → ℤ → ℝ) :
    ∑ q ∈ Finset.Icc z (z + 1), weight y q * ∏ i, g i (q i) =
      ∏ i, ∑ m ∈ Finset.Icc (z i) (z i + 1), max 0 (1 - |y i - (m - 1 / 2)|) * g i m := by
  rw [Finset.prod_univ_sum, Pi.Icc_eq]
  exact Finset.sum_congr rfl fun q _ => (Finset.prod_mul_distrib ..).symm

theorem sum_weight {y : Vec d} {z : Fin d → ℤ} (hy : y - intVec z ∈ closedCell d) :
    ∑ q ∈ Finset.Icc z (z + 1), weight y q = 1 := by
  have h := sum_weight_mul (y := y) (z := z) fun _ _ => (1 : ℝ)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one fun i _ => ?_
  have h1 := sum_hat (t := y i) (k := z i) (hy i) fun _ => 1
  simp only [mul_one] at h1
  rw [h1]; ring

/-- The first moments of the weights. -/
theorem sum_weight_mul_coord {y : Vec d} {z : Fin d → ℤ} (hy : y - intVec z ∈ closedCell d)
    (j : Fin d) : ∑ q ∈ Finset.Icc z (z + 1), weight y q * ((q j : ℝ) - 1 / 2) = y j := by
  have h := sum_weight_mul (y := y) (z := z)
    fun i m => if i = j then (m : ℝ) - 1 / 2 else 1
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.prod_eq_single j]
  · have h1 := sum_hat (t := y j) (k := z j) (hy j) fun m => (m : ℝ) - 1 / 2
    simp only [ite_true]
    rw [h1]; push_cast; ring
  · intro i _ hij
    have h1 := sum_hat (t := y i) (k := z i) (hy i) fun _ => 1
    simp only [mul_one] at h1
    simp only [hij, ite_false, mul_one]
    rw [h1]; ring
  · exact fun h => absurd (Finset.mem_univ j) h

theorem cornerInterp_sub (f g : (Fin d → ℤ) → ℝ) (y : Vec d) :
    cornerInterp (fun q => f q - g q) y = cornerInterp f y - cornerInterp g y := by
  obtain ⟨z, hz⟩ := exists_mem_closedCell y
  simp only [cornerInterp_eq_sum _ hz, mul_sub, Finset.sum_sub_distrib]

theorem cornerInterp_affine (p y : Vec d) (e : ℝ) :
    cornerInterp (fun q => (∑ j, p j * ((q j : ℝ) - 1 / 2)) + e) y = vecDot p y + e := by
  obtain ⟨z, hz⟩ := exists_mem_closedCell y
  rw [cornerInterp_eq_sum _ hz]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_weight hz, one_mul, Finset.sum_comm, vecDot]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_weight_mul_coord hz j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The maximum principle on a closed cell. -/
theorem abs_cornerInterp_sub_le (f : (Fin d → ℤ) → ℝ) {y : Vec d} {z : Fin d → ℤ}
    (hy : y - intVec z ∈ closedCell d) {b M : ℝ}
    (hf : ∀ q ∈ Finset.Icc z (z + 1), |f q - b| ≤ M) : |cornerInterp f y - b| ≤ M := by
  have h : cornerInterp f y - b = ∑ q ∈ Finset.Icc z (z + 1), weight y q * (f q - b) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight hy, one_mul,
      cornerInterp_eq_sum f hy]
  rw [h]
  calc |∑ q ∈ Finset.Icc z (z + 1), weight y q * (f q - b)|
      ≤ ∑ q ∈ Finset.Icc z (z + 1), weight y q * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul, abs_of_nonneg (weight_nonneg y q)]
        exact mul_le_mul_of_nonneg_left (hf q hq) (weight_nonneg y q)
    _ = M := by rw [← Finset.sum_mul, sum_weight hy, one_mul]

private theorem abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => ha0 i)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one₀ (fun i _ => ha0 i) fun i _ => ha1 i)
    · rw [abs_mul, abs_of_nonneg (hb0 j)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb1 j)).trans ih

theorem abs_weight_sub_le (y y' : Vec d) (q : Fin d → ℤ) :
    |weight y q - weight y' q| ≤ d * eucDist y y' := by
  refine (abs_prod_sub_prod_le_sum _ _ _ (fun _ => le_max_left _ _) (fun _ => hat_le_one _)
    (fun _ => le_max_left _ _) fun _ => hat_le_one _).trans ?_
  have h : ∀ i, |max 0 (1 - |y i - (q i - 1 / 2)|) - max 0 (1 - |y' i - (q i - 1 / 2)|)| ≤
      eucDist y y' := by
    intro i
    have h2 : |y i - y' i| ≤ eucDist y y' := by
      refine Real.abs_le_sqrt ?_
      have h3 := Finset.single_le_sum (f := fun j => (y - y') j * (y - y') j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa only [sq, vecNormSq, vecDot, Pi.sub_apply] using h3
    refine le_trans ?_ h2
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - |y i - (q i - 1 / 2)| - (1 - |y' i - (q i - 1 / 2)|) =
      |y' i - (q i - 1 / 2)| - |y i - (q i - 1 / 2)| by ring]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [abs_sub_comm (y i)]; congr 1; ring
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_Icc_add_one (z : Fin d → ℤ) : (Finset.Icc z (z + 1)).card = 2 ^ d := by
  rw [Pi.card_Icc]
  have h : ∀ i, (Finset.Icc (z i) ((z + 1) i)).card = 2 := fun i => by
    simp only [Pi.add_apply, Pi.one_apply, Int.card_Icc]; omega
  rw [Finset.prod_congr rfl fun i _ => h i]
  simp

/-- The Lipschitz bound, between any two points. -/
theorem abs_cornerInterp_diff_le (f : (Fin d → ℤ) → ℝ) {y y' : Vec d} {z z' : Fin d → ℤ}
    (hy : y - intVec z ∈ closedCell d) (hy' : y' - intVec z' ∈ closedCell d) {b M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ q, q ∈ Finset.Icc z (z + 1) ∨ q ∈ Finset.Icc z' (z' + 1) → |f q - b| ≤ M) :
    |cornerInterp f y - cornerInterp f y'| ≤ 2 ^ (d + 1) * d * M * eucDist y y' := by
  set S := Finset.Icc z (z + 1) ∪ Finset.Icc z' (z' + 1) with hS
  have key : ∀ (w : Vec d) (x : Fin d → ℤ), w - intVec x ∈ closedCell d →
      Finset.Icc x (x + 1) ⊆ S → ∀ g : (Fin d → ℤ) → ℝ,
        ∑ q ∈ S, weight w q * g q = cornerInterp g w := by
    intro w x hw hx g
    rw [cornerInterp_eq_sum g hw]
    exact (Finset.sum_subset hx fun q _ hq => by rw [weight_eq_zero hw hq, zero_mul]).symm
  have h1 := key y z hy Finset.subset_union_left
  have h2 := key y' z' hy' Finset.subset_union_right
  have h3 : cornerInterp f y - cornerInterp f y' =
      ∑ q ∈ S, (weight y q - weight y' q) * (f q - b) := by
    have e1 := h1 fun _ => (1 : ℝ)
    have e2 := h2 fun _ => (1 : ℝ)
    rw [cornerInterp_eq_sum _ hy] at e1
    rw [cornerInterp_eq_sum _ hy'] at e2
    simp only [mul_one, sum_weight hy] at e1
    simp only [mul_one, sum_weight hy'] at e2
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, e1, e2, h1 f, h2 f]
    ring
  have hD : 0 ≤ (d : ℝ) * eucDist y y' := mul_nonneg d.cast_nonneg (eucDist_nonneg _ _)
  have hcard : (S.card : ℝ) ≤ 2 ^ (d + 1) := by
    have : S.card ≤ 2 ^ d + 2 ^ d := by
      refine (Finset.card_union_le _ _).trans_eq ?_
      rw [card_Icc_add_one, card_Icc_add_one]
    rw [pow_succ, mul_two]
    exact_mod_cast this
  rw [h3]
  calc |∑ q ∈ S, (weight y q - weight y' q) * (f q - b)|
      ≤ ∑ _q ∈ S, (d : ℝ) * eucDist y y' * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_weight_sub_le y y' q) (hf q (Finset.mem_union.1 hq))
          (abs_nonneg _) hD
    _ = S.card * ((d : ℝ) * eucDist y y' * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (d + 1) * ((d : ℝ) * eucDist y y' * M) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hD hM)
    _ = 2 ^ (d + 1) * d * M * eucDist y y' := by ring

end HDHC.Interp
