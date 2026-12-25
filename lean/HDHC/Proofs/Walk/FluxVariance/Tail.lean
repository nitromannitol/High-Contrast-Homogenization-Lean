module

public import HDHC.Proofs.Walk.FluxVariance.Mass
public import HDHC.Proofs.Walk.WalkProjection.Paths
public import HDHC.Proofs.Walk.AffineResolvent.Expect

/-!
# The starts outside the set of (6.5): pointwise estimates

Helpers for node (6.6). Cauchy-Schwarz for the near starts; for the far starts the mark vanishes
unless the range of the path is long. -/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.W8

variable {d n : ℕ}

theorem sq_vecDot_le (p v : Vec d) : vecDot p v ^ 2 ≤ vecNormSq p * ((d : ℝ) * ‖v‖ ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p v
  have h2 : ∑ i, p i ^ 2 = vecNormSq p := Finset.sum_congr rfl fun i _ => sq (p i)
  have h3 : ∑ i, v i ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => ‖v‖ ^ 2) fun i _ => ?_).trans (by simp)
    have h4 := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h4
    exact sq_le_sq' (by linarith [neg_le_abs (v i)]) (by linarith [le_abs_self (v i)])
  refine h1.trans ?_
  rw [h2]
  exact mul_le_mul_of_nonneg_left h3 (vecNormSq_nonneg p)

/-- Cauchy-Schwarz for the near starts. -/
theorem sq_tsum_ofReal_le {α : Type*} (r w f : α → ℝ) (hr : ∀ a, 0 ≤ r a) :
    (∑' a, ENNReal.ofReal (r a * |f a| * |w a|)) ^ 2 ≤
      (∑' a, ENNReal.ofReal (r a * w a ^ 2)) * ∑' a, ENNReal.ofReal (r a * f a ^ 2) := by
  have h := tsum_mul_sq_le (fun a => ENNReal.ofReal (r a)) (fun a => ENNReal.ofReal |w a|)
    fun a => ENNReal.ofReal |f a|
  have h1 : ∀ a, ENNReal.ofReal (r a) * (ENNReal.ofReal |w a| * ENNReal.ofReal |f a|) =
      ENNReal.ofReal (r a * |f a| * |w a|) := fun a => by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (hr a)]
    congr 1
    ring
  have h2 : ∀ (g : α → ℝ) a, ENNReal.ofReal (r a) * ENNReal.ofReal |g a| ^ 2 =
      ENNReal.ofReal (r a * g a ^ 2) := fun g a => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul (hr a)]
  simp only [h1, h2] at h
  exact h

/-- The mean of the mark, by Cauchy-Schwarz on the paths where it does not vanish. -/
theorem sq_enorm_expect_le {ι V : Type} (W : KilledWalk ι V) (hW : W.IsAdmissible) (y : V)
    (Z : List (WalkStep ι V) → ℝ) (Φ : List (WalkStep ι V) → ℝ≥0∞)
    (hΦ : ∀ l, W.pathWeight y l ≠ 0 → Z l ≠ 0 → 1 ≤ Φ l) :
    ‖W.expect y Z‖ₑ ^ 2 ≤ W.lexpect y (fun l => ENNReal.ofReal (Z l ^ 2)) * W.lexpect y Φ := by
  have hfin : ∀ l, W.pathWeight y l ≠ ∞ := fun l => by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← KilledWalk.tsum_pathWeight hW y]
    exact ENNReal.le_tsum (f := fun l => W.pathWeight y l) l
  have h1 : ‖W.expect y Z‖ₑ ≤
      ∑' l, W.pathWeight y l * (ENNReal.ofReal |Z l| * min 1 (Φ l)) := by
    have h2 : ∀ l, ‖(W.pathWeight y l).toReal * Z l‖ₑ =
        W.pathWeight y l * (ENNReal.ofReal |Z l| * min 1 (Φ l)) := fun l => by
      rw [enorm_mul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hfin l), Real.enorm_eq_ofReal_abs]
      by_cases h0 : W.pathWeight y l = 0
      · simp [h0]
      by_cases hz : Z l = 0
      · simp [hz]
      rw [min_eq_left (hΦ l h0 hz), mul_one]
    rw [KilledWalk.expect]
    exact enorm_tsum_le_tsum_enorm.trans_eq (tsum_congr h2)
  refine (pow_le_pow_left' h1 2).trans ((tsum_mul_sq_le _ _ _).trans ?_)
  refine mul_le_mul' (le_of_eq (tsum_congr fun l => ?_)) (ENNReal.tsum_le_tsum fun l => ?_)
  · rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (min_le_right 1 (Φ l))
    rw [sq]
    exact mul_le_of_le_one_right' (min_le_left _ _)

/-- A path that comes next to the support of the data from a far start has a long range. -/
theorem le_rangeSize_of_near (hd : 1 ≤ d) {y : Contact d n}
    {l : List (WalkStep (Fin d → ℤ) (Contact d n))} {v : Contact d n}
    (hv : v ∈ WalkPath.positions y l) {x₀ : Vec d} {z : Fin d → ℤ} {r0 : ℝ}
    (hr0 : 2 ≤ r0) (hz : ∀ i, |(z i : ℝ) - x₀ i| ≤ r0 / 2)
    (hvz : ∀ i, |v.1 i - z i| ≤ 1) (hy : r0 < ‖y.point - x₀‖) :
    ‖y.point - x₀‖ / 2 ≤ rangeSize y l := by
  have hmem : v.1 ∈ WalkPath.visited Prod.fst y l := ⟨v, hv, rfl⟩
  have h1 : ‖y.point - x₀‖ ≤
      Metric.diam (WalkPath.visited Prod.fst y l) + 3 / 2 + r0 / 2 := by
    have hD : 0 ≤ Metric.diam (WalkPath.visited Prod.fst y l) := Metric.diam_nonneg
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h2 := abs_sub_le_diam hmem i
    have h3 : |(y.point i) - y.1 i| ≤ 1 / 2 := by
      have h := (norm_le_pi_norm (y.point - intVec y.1) i).trans
        (WalkW7.norm_point_sub_cell_le y)
      simpa [intVec, Real.norm_eq_abs] using h
    have h4 : |(v.1 i : ℝ) - z i| ≤ 1 := by exact_mod_cast hvz i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h5 := abs_sub_le (y.point i) (y.1 i : ℝ) (v.1 i : ℝ)
    have h6 := abs_sub_le (y.point i) (v.1 i : ℝ) (z i : ℝ)
    have h7 := abs_sub_le (y.point i) (z i : ℝ) (x₀ i)
    rw [abs_sub_comm (y.1 i : ℝ)] at h5
    linarith [hz i]
  have h8 : (1 : ℝ) ≤ (WalkPath.visited Prod.fst y l).ncard := by
    have := hd
    exact_mod_cast (Set.ncard_pos (finite_visited y l)).2 ⟨v.1, hmem⟩
  rw [rangeSize]
  linarith

/-- The distance of the cell of a far start to the lower corner of the data. -/
theorem one_add_latticeSize_le {y : Contact d n} {x₀ : Vec d} {z : Fin d → ℤ} {r0 : ℝ}
    (hr0 : 2 ≤ r0) (hz : ∀ i, |(z i : ℝ) - x₀ i| ≤ r0 / 2) (hy : r0 < ‖y.point - x₀‖) :
    1 + (latticeSize (y.1 - z) : ℝ) ≤ 3 * ‖y.point - x₀‖ := by
  have h1 : latticeSize (y.1 - z) ≤ ⌊2 * ‖y.point - x₀‖⌋₊ := by
    refine Finset.sup_le fun i _ => ?_
    refine Nat.le_floor ?_
    have h2 : |(y.1 i : ℝ) - x₀ i| ≤ ‖y.point - x₀‖ + 1 / 2 :=
      abs_cell_sub_le le_rfl i
    have h3 := abs_sub_le (y.1 i : ℝ) (x₀ i) (z i : ℝ)
    rw [abs_sub_comm (x₀ i)] at h3
    rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
    linarith [hz i]
  have h4 : (latticeSize (y.1 - z) : ℝ) ≤ 2 * ‖y.point - x₀‖ :=
    (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  linarith

/-- The powers of the distance that are left after the moment of the range. -/
theorem inv_pow_far_le {N r0 L : ℝ} {m k : ℕ} (hr0 : 0 < r0) (hN : r0 ≤ N) (hL : 0 < L)
    (hLN : L ≤ 3 * N) : (N ^ (m + k))⁻¹ ≤ (r0 ^ m)⁻¹ * (3 ^ k * (L ^ k)⁻¹) := by
  have hN0 : 0 < N := hr0.trans_le hN
  rw [pow_add, mul_inv]
  refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hN _)) ?_
    (by positivity) (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
    mul_comm, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ hL.le (by linarith) _

end HDHC.W8
