module

public import HDHC.Statements.Walk.VisitedCellsMoments
public import HDHC.Proofs.Walk.VisitedCells
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Moments of the number of visited cells

`VisitedCellsMoments.Stmt` from `HittingBound.Stmt` and `WalkInvariance.Stmt`: The moments are
summed from the geometric tail bound of `q` lifetimes.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

open KilledWalk

theorem VisitedCellsMoments.proof_of (hH : HittingBound.Stmt) (hI : WalkInvariance.Stmt) :
    VisitedCellsMoments.Stmt := by
  have hV := VisitedCells.proof_of hH hI
  intro c₀ q k
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1 + q) ^ k * (1 / 2) ^ n := by
    have h1 : Summable fun n : ℕ => ((n : ℝ)) ^ k * (1 / 2 : ℝ) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
    have h2 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n)
      (q + 1)).2 h1
    refine (h2.mul_left ((2 : ℝ) ^ (q + 1))).congr fun n => ?_
    have h3 : (2 : ℝ) ^ (q + 1) * (1 / 2) ^ (n + (q + 1)) = (1 / 2) ^ n := by
      rw [pow_add (1 / 2 : ℝ), mul_left_comm, ← mul_pow]
      norm_num
    have h4 : ((n + (q + 1) : ℕ) : ℝ) = (n : ℝ) + 1 + q := by
      push_cast
      ring
    rw [← h3, h4]
    ring
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1 + q) ^ k * (1 / 2) ^ n with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set a : ℝ := 2 * |c₀| + 3 with ha
  have ha0 : 0 ≤ a := by positivity
  set E : ℝ := (a * q) ^ k * ((q : ℝ) ^ k + S) with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (add_nonneg (by positivity) hS0)
  refine ⟨1 + E, fun ι V I _ _ _ W hW ht cell h hfam x => ?_⟩
  have ht0 : 0 ≤ W.time := zero_le_one.trans ht
  have htk : 1 ≤ W.time ^ k := one_le_pow₀ ht
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have h1 : W.lexpectLifetimes q x
        (fun l => ((WalkPath.visited cell x l).ncard : ℝ≥0∞) ^ k) = 1 := by
      have hv : WalkPath.visited cell x ([] : List (WalkStep ι V)) = {cell x} := by
        ext z
        simp [WalkPath.visited, WalkPath.positions, eq_comm]
      rw [hq, lexpectLifetimes, tsum_eq_single []]
      · simp [lifetimesWeight, hv]
      · intro L hL
        cases L with
        | nil => exact absurd rfl hL
        | cons l L => simp [lifetimesWeight]
    rw [h1, ENNReal.one_le_ofReal]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hE0) htk
  have hc0 : 0 ≤ c₀ := (Nat.cast_nonneg _).trans (hfam.card_le x)
  set M : ℕ := ⌈2 * (c₀ + W.time)⌉₊ with hM
  have hpos : 0 < 2 * (c₀ + W.time) := by linarith only [hc0, ht]
  have hM0 : 0 < M := Nat.ceil_pos.2 hpos
  have hMa : (M : ℝ) ≤ a * W.time := by
    have h1 := Nat.ceil_lt_add_one hpos.le
    have h2 : |c₀| ≤ |c₀| * W.time := le_mul_of_one_le_right (abs_nonneg _) ht
    have h3 : c₀ ≤ |c₀| := le_abs_self _
    rw [← hM] at h1
    rw [ha]
    linarith only [h1, h2, h3, ht]
  have htail := (((hV ι V I W hW ht cell h c₀ hfam).2.2 q hq).2.1 x)
  set f : ℕ → ℕ := fun n => q * (n + q) * M with hf
  -- the pointwise bound
  have hpt : ∀ l : List (WalkStep ι V),
      ((WalkPath.visited cell x l).ncard : ℝ≥0∞) ^ k ≤ ((q * q * M : ℕ) : ℝ≥0∞) ^ k +
        ∑' n : ℕ, ((f (n + 1) : ℕ) : ℝ≥0∞) ^ k *
          {l | f n < (WalkPath.visited cell x l).ncard}.indicator 1 l := by
    intro l
    set N := (WalkPath.visited cell x l).ncard with hN
    by_cases h0 : N ≤ q * q * M
    · exact le_add_right (pow_le_pow_left' (Nat.cast_le.2 h0) k)
    have hex : ∃ n, N ≤ f n := by
      refine ⟨N, ?_⟩
      have h1 : N ≤ N + q := Nat.le_add_right _ _
      exact h1.trans ((Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_right _ hM0))
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≠ 0 := by
      intro h
      rw [h] at h1
      exact h0 (by simpa [hf] using h1)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h2
    have h3 : f n < N := not_le.1 (Nat.find_min hex (by omega))
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
    have h4 : N ≤ f (n + 1) := by rwa [hn] at h1
    have h5 : {l | f n < (WalkPath.visited cell x l).ncard}.indicator
        (1 : List (WalkStep ι V) → ℝ≥0∞) l = 1 := by
      rw [Set.indicator_of_mem (show l ∈ {l | f n < (WalkPath.visited cell x l).ncard} from h3),
        Pi.one_apply]
    rw [h5, mul_one]
    exact pow_le_pow_left' (Nat.cast_le.2 h4) k
  have h1 : W.lexpectLifetimes q x (fun l => ((WalkPath.visited cell x l).ncard : ℝ≥0∞) ^ k) ≤
      ((q * q * M : ℕ) : ℝ≥0∞) ^ k +
        ∑' n : ℕ, ((f (n + 1) : ℕ) : ℝ≥0∞) ^ k * (1 / 2) ^ n := by
    have h2 : W.lexpectLifetimes q x (fun l => ((WalkPath.visited cell x l).ncard : ℝ≥0∞) ^ k) ≤
        ∑' L, W.lifetimesWeight q x L * (((q * q * M : ℕ) : ℝ≥0∞) ^ k) +
          ∑' L, ∑' n : ℕ, ((f (n + 1) : ℕ) : ℝ≥0∞) ^ k * (W.lifetimesWeight q x L *
            {l | f n < (WalkPath.visited cell x l).ncard}.indicator 1 L.flatten) := by
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun L => ?_
      refine (mul_le_mul_right (hpt L.flatten) _).trans_eq ?_
      rw [mul_add, ← ENNReal.tsum_mul_left]
      congr 1
      exact tsum_congr fun n => by ring
    refine h2.trans (add_le_add ?_ ?_)
    · rw [ENNReal.tsum_mul_right, tsum_lifetimesWeight hW, one_mul]
    · rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (htail n) _
  -- the sum of the series
  have h2 : ∀ n : ℕ, ((f (n + 1) : ℕ) : ℝ≥0∞) ^ k * (1 / 2) ^ n =
      ENNReal.ofReal (((q : ℝ) * M) ^ k * (((n : ℝ) + 1 + q) ^ k * (1 / 2) ^ n)) := by
    intro n
    have h3 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h3, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hf]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    ring
  rw [tsum_congr h2, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (hsum.mul_left _), tsum_mul_left, ← hS, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hS0)] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : ((q : ℝ) * M) ^ k ≤ (a * q) ^ k * W.time ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    refine (mul_le_mul_of_nonneg_left hMa (Nat.cast_nonneg q)).trans_eq (by ring)
  have h4 : (((q * q * M : ℕ) : ℝ)) ^ k = ((q : ℝ) * M) ^ k * (q : ℝ) ^ k := by
    rw [← mul_pow]
    push_cast
    ring
  rw [h4, ← mul_add]
  refine (mul_le_mul_of_nonneg_right h3 (add_nonneg (by positivity) hS0)).trans ?_
  have h5 : (a * q) ^ k * W.time ^ k * ((q : ℝ) ^ k + S) = E * W.time ^ k := by
    rw [hE]; ring
  rw [h5]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans htk)

end HDHC
