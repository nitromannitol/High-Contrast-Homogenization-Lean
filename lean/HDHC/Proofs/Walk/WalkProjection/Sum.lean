module

public import HDHC.Proofs.Walk.WalkProjection.Paths

/-!
# The range of a path: sums over starts, and the summability of the far weight

The estimate on one path is summed over the starts with their masses. The first term is controlled
by the averaged hitting bound of (5.5), the second one by a high moment of the range. -/

@[expose] public section

open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ}

/-! ## Expectations over successive lifetimes -/

section Lifetimes

variable {ι V : Type*} (W : KilledWalk ι V) (q : ℕ) (x : V)

theorem lexpectLifetimes_mono {Φ Ψ : List (WalkStep ι V) → ℝ≥0∞} (h : ∀ l, Φ l ≤ Ψ l) :
    W.lexpectLifetimes q x Φ ≤ W.lexpectLifetimes q x Ψ :=
  ENNReal.tsum_le_tsum fun L => mul_le_mul_right (h L.flatten) _

theorem lexpectLifetimes_add (Φ Ψ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes q x (fun l => Φ l + Ψ l) =
      W.lexpectLifetimes q x Φ + W.lexpectLifetimes q x Ψ := by
  unfold KilledWalk.lexpectLifetimes
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun L => mul_add _ _ _

theorem lexpectLifetimes_const_mul (a : ℝ≥0∞) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes q x (fun l => a * Φ l) = a * W.lexpectLifetimes q x Φ := by
  unfold KilledWalk.lexpectLifetimes
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun L => mul_left_comm _ _ _

theorem lexpectLifetimes_mul_const (Φ : List (WalkStep ι V) → ℝ≥0∞) (a : ℝ≥0∞) :
    W.lexpectLifetimes q x (fun l => Φ l * a) = W.lexpectLifetimes q x Φ * a := by
  simp only [mul_comm _ a, lexpectLifetimes_const_mul]

theorem lexpectLifetimes_sum {α : Type*} (s : Finset α)
    (Φ : α → List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes q x (fun l => ∑ i ∈ s, Φ i l) =
      ∑ i ∈ s, W.lexpectLifetimes q x (Φ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [KilledWalk.lexpectLifetimes]
  | insert a s ha ih => simp only [Finset.sum_insert ha, lexpectLifetimes_add, ih]

end Lifetimes

/-- The estimate on all paths from a finite set of starts. -/
theorem sum_lexpect_card_mul_sum_le
    (W : KilledWalk (Fin d → ℤ) (Contact d n)) (q : ℕ) (G : (Fin d → ℤ) → ℝ≥0∞)
    (Y : Finset (Contact d n)) {lo hi : Fin d → ℤ} (hY : ∀ y ∈ Y, y.1 ∈ Finset.Icc lo hi)
    (K J : ℕ) {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL0 : 0 ≤ L) (hL : ∀ i, (hi i : ℝ) - lo i ≤ L)
    {M : ℝ≥0∞} (hfar : ∀ y ∈ Y, W.lexpectLifetimes q y
      (fun l => ENNReal.ofReal (rangeSize y l ^ (J + 1))) ≤ M)
    {N : (Fin d → ℤ) → ℝ≥0∞} (hnear : ∀ z, ∑ y ∈ Y, ENNReal.ofReal (W.mass y) *
      W.lexpectLifetimes q y ({l | z ∈ WalkPath.visited Prod.fst y l}.indicator 1) ≤ N z) :
    ∑ y ∈ Y, ENNReal.ofReal (W.mass y) * W.lexpectLifetimes q y
        (fun l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd K y l, G z) ≤
      ENNReal.ofReal ρ * (∑ z ∈ growBox lo hi (K + ⌈ρ⌉₊), G z * ∑ z' ∈ latticeBox K z, N z') +
        M * (∑ y ∈ Y, ENNReal.ofReal (W.mass y)) * ∑' z, G z * farWeight lo K J ρ L z := by
  set A := growBox lo hi (K + ⌈ρ⌉₊) with hA
  set F := ∑' z, G z * farWeight lo K J ρ L z with hF
  set P : Contact d n → (Fin d → ℤ) → ℝ≥0∞ := fun y z => W.lexpectLifetimes q y
    ({l | z ∈ WalkPath.visited Prod.fst y l}.indicator 1) with hP
  have h1 : ∀ y ∈ Y, W.lexpectLifetimes q y
      (fun l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd K y l, G z) ≤
      ENNReal.ofReal ρ * (∑ z ∈ A, G z * ∑ z' ∈ latticeBox K z, P y z') + M * F := fun y hy => by
    refine (lexpectLifetimes_mono W q y fun l =>
      card_mul_sum_le G y l (hY y hy) K J hρ hL0 hL).trans ?_
    rw [lexpectLifetimes_add, lexpectLifetimes_const_mul, lexpectLifetimes_sum,
      lexpectLifetimes_mul_const]
    refine add_le_add (mul_le_mul_right (Finset.sum_le_sum fun z _ => le_of_eq ?_) _)
      (mul_le_mul_left (hfar y hy) _)
    rw [lexpectLifetimes_const_mul, lexpectLifetimes_sum]
  refine (Finset.sum_le_sum fun y hy => mul_le_mul_right (h1 y hy) _).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · have h2 : ∑ y ∈ Y, ENNReal.ofReal (W.mass y) *
        (ENNReal.ofReal ρ * ∑ z ∈ A, G z * ∑ z' ∈ latticeBox K z, P y z') =
        ENNReal.ofReal ρ * ∑ z ∈ A, G z * ∑ z' ∈ latticeBox K z,
          ∑ y ∈ Y, ENNReal.ofReal (W.mass y) * P y z' := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h2]
    exact mul_le_mul_right (Finset.sum_le_sum fun z _ => mul_le_mul_right
      (Finset.sum_le_sum fun z' _ => hnear z') _) _
  · rw [← Finset.sum_mul]
    ring

/-! ## The far weight is summable -/

theorem tsum_pi_prod (f : ℤ → ℝ≥0∞) :
    ∀ d : ℕ, ∑' z : Fin d → ℤ, ∏ i, f (z i) = (∑' k, f k) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).tsum_eq fun z => ∏ i, f (z i),
      ENNReal.tsum_prod', pow_succ', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← tsum_pi_prod f d, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem tsum_inv_one_add_abs_sq_ne_top :
    ∑' k : ℤ, ENNReal.ofReal (((1 + |(k : ℝ)|) ^ 2)⁻¹) ≠ ∞ := by
  have h1 : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 + if k = 0 then 1 else 0 :=
    h1.add (hasSum_ite_eq 0 1).summable
  have h3 : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
      rw [ite_eq_right hk, add_zero, one_div, ← sq_abs (k : ℝ)]
      exact inv_anti₀ (pow_pos hk' 2) (pow_le_pow_left₀ hk'.le (by linarith) 2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h3]
  exact ENNReal.ofReal_ne_top

/-- `Σ_{z ∈ ℤ^d} (1 + |z|)^{-2d}`, or a bound for it. -/
noncomputable def latticeSum (d : ℕ) : ℝ≥0∞ :=
  (∑' k : ℤ, ENNReal.ofReal (((1 + |(k : ℝ)|) ^ 2)⁻¹)) ^ d

theorem latticeSum_ne_top (d : ℕ) : latticeSum d ≠ ∞ :=
  ENNReal.pow_ne_top tsum_inv_one_add_abs_sq_ne_top

theorem tsum_inv_latticeSize_le (d : ℕ) :
    ∑' z : Fin d → ℤ, ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹) ≤
      latticeSum d := by
  rw [latticeSum, ← tsum_pi_prod]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
  have h : ∀ i, |(z i : ℝ)| ≤ latticeSize z := fun i => by
    have h1 : (z i).natAbs ≤ latticeSize z :=
      Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
    have h2 : (((z i).natAbs : ℕ) : ℝ) ≤ latticeSize z := by exact_mod_cast h1
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  rw [pow_mul]
  refine (Finset.prod_le_prod₀ (g := fun _ : Fin d => (1 + (latticeSize z : ℝ)) ^ 2)
    (fun i _ => by positivity) fun i _ =>
    pow_le_pow_left₀ (by positivity) (by linarith [h i]) 2).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sum of the far weight, with `J = e + 2d`: the exponent `e` of `ρ` can be taken large, and
the dependence on the side of the box does not depend on `e`. -/
theorem tsum_farWeight_le (lo : Fin d → ℤ) (K e : ℕ) {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L) :
    ∑' z, farWeight lo K (e + 2 * d) ρ L z ≤
      ENNReal.ofReal ((K + L + 2) ^ (2 * d) * (ρ ^ e)⁻¹) * latticeSum d := by
  have hρ0 : 0 < ρ := by linarith
  have hC : (1 : ℝ) ≤ K + L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have h : ∀ z, farWeight lo K (e + 2 * d) ρ L z ≤
      ENNReal.ofReal ((K + L + 2) ^ (2 * d) * (ρ ^ e)⁻¹) *
        ENNReal.ofReal (((1 + (latticeSize (z - lo) : ℝ)) ^ (2 * d))⁻¹) := fun z => by
    rw [farWeight, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set m : ℝ := ((latticeSize (z - lo) : ℕ) : ℝ) with hm
    set M := max ρ (m - K - L) with hM
    have hM1 : 1 ≤ M := hρ.trans (le_max_left _ _)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have h1 : 1 + m ≤ (K + L + 2) * M := by
      rcases le_or_gt 1 (m - K - L) with h | h
      · have h2 : m - K - L ≤ M := le_max_right _ _
        have h3 : 0 ≤ (K : ℝ) + L + 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left (h.trans h2) h3]
      · have h2 : K + L + 2 ≤ (K + L + 2) * M := le_mul_of_one_le_right (by linarith) hM1
        linarith
    have h4 : ρ ^ e * (1 + m) ^ (2 * d) ≤ (K + L + 2) ^ (2 * d) * M ^ (e + 2 * d) := by
      have h5 : ρ ^ e ≤ M ^ e := pow_le_pow_left₀ hρ0.le (le_max_left _ _) e
      have h6 : (1 + m) ^ (2 * d) ≤ ((K + L + 2) * M) ^ (2 * d) :=
        pow_le_pow_left₀ (by linarith) h1 _
      refine (mul_le_mul h5 h6 (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, pow_add]
      ring
    have hM0 : 0 < M := by linarith
    have h7 : 0 < ρ ^ e := pow_pos hρ0 e
    have h8 : 0 < (1 + m) ^ (2 * d) := pow_pos (by linarith) _
    have h9 : 0 < M ^ (e + 2 * d) := pow_pos hM0 _
    have h10 : (K + L + 2) ^ (2 * d) * (ρ ^ e)⁻¹ * ((1 + m) ^ (2 * d))⁻¹ =
        (K + L + 2) ^ (2 * d) / (ρ ^ e * (1 + m) ^ (2 * d)) := by
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [h10, le_div_iff₀ (mul_pos h7 h8), inv_mul_le_iff₀ h9]
    exact h4.trans (le_of_eq (mul_comm _ _))
  refine (ENNReal.tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) (tsum_inv_latticeSize_le d)) _
  exact (Equiv.subRight lo).tsum_eq fun z => ENNReal.ofReal
    (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹)

end HDHC.W8
