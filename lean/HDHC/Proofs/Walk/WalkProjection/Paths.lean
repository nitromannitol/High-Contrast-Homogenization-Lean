module

public import HDHC.Proofs.Walk.WalkProjection.Samples
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Int

/-!
# The range of a path: the deterministic part of the projection estimate

The step after PROJ. For a path whose range is small the changed cells lie in a deterministic box
around the starts and are counted by the cells that the path visits. For a path with a large range a
weight that is summable over all cells is inserted, and the loss is paid by a high moment of the
range. -/

@[expose] public section

open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ}

/-! ## Boxes -/

/-- The box `[lo, hi]` enlarged by `m` in every direction. -/
def growBox (lo hi : Fin d → ℤ) (m : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i => lo i - m) fun i => hi i + m

theorem mem_growBox {lo hi z : Fin d → ℤ} {m : ℕ} :
    z ∈ growBox lo hi m ↔ ∀ i, lo i - m ≤ z i ∧ z i ≤ hi i + m := by
  simp only [growBox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem card_growBox_le {lo hi : Fin d → ℤ} {m : ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i, (hi i : ℝ) - lo i + 1 ≤ L) :
    ((growBox lo hi m).card : ℝ) ≤ (L + 2 * m) ^ d := by
  rw [growBox, Pi.card_Icc]
  push_cast
  refine (Finset.prod_le_prod₀ (g := fun _ => L + 2 * (m : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  have h : (((hi i + m + 1 - (lo i - m)).toNat : ℕ) : ℝ) =
      max ((hi i : ℝ) - lo i + 1 + 2 * m) 0 := by
    have h1 : (((hi i + m + 1 - (lo i - m)).toNat : ℕ) : ℤ) =
        max (hi i + m + 1 - (lo i - m)) 0 := Int.toNat_eq_max _
    have h2 := congrArg (fun k : ℤ => (k : ℝ)) h1
    simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_add, Int.cast_one,
      Int.cast_zero] at h2
    rw [h2]
    congr 1
    ring
  rw [h]
  exact max_le (by linarith [hL i]) (by positivity)

/-! ## The visited cells -/

theorem finite_visited (y : Contact d n) (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    (WalkPath.visited Prod.fst y l).Finite := by
  refine ((WalkPath.positions y l).finite_toSet.image Prod.fst).subset ?_
  rintro z ⟨v, hv, rfl⟩
  exact ⟨v, hv, rfl⟩

theorem start_mem_visited (y : Contact d n) (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    y.1 ∈ WalkPath.visited Prod.fst y l :=
  ⟨y, by simp [WalkPath.positions], rfl⟩

/-- The visited cells as a finite set. -/
noncomputable def visitedFinset (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) : Finset (Fin d → ℤ) :=
  (finite_visited y l).toFinset

theorem mem_visitedFinset {y : Contact d n} {l : List (WalkStep (Fin d → ℤ) (Contact d n))}
    {z : Fin d → ℤ} : z ∈ visitedFinset y l ↔ z ∈ WalkPath.visited Prod.fst y l :=
  Set.Finite.mem_toFinset _

theorem card_visitedFinset (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    (visitedFinset y l).card = (WalkPath.visited Prod.fst y l).ncard :=
  (Set.ncard_eq_toFinset_card _ (finite_visited y l)).symm

/-- The cells at distance at most `K` from the range of the path. -/
noncomputable def rangeNbhd (K : ℕ) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) : Finset (Fin d → ℤ) :=
  (visitedFinset y l).biUnion (latticeBox K)

/-- `1 + |𝓡| + diam 𝓡`. -/
noncomputable def rangeSize (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) : ℝ :=
  1 + (WalkPath.visited Prod.fst y l).ncard + Metric.diam (WalkPath.visited Prod.fst y l)

/-- The weight of a far cell. -/
noncomputable def farWeight (lo : Fin d → ℤ) (K J : ℕ) (ρ L : ℝ) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max ρ ((latticeSize (z - lo) : ℝ) - K - L)) ^ J)⁻¹

theorem abs_sub_le_diam {y : Contact d n} {l : List (WalkStep (Fin d → ℤ) (Contact d n))}
    {v : Fin d → ℤ} (hv : v ∈ WalkPath.visited Prod.fst y l) (i : Fin d) :
    |(v i : ℝ) - y.1 i| ≤ Metric.diam (WalkPath.visited Prod.fst y l) := by
  rw [← Int.dist_eq]
  exact (dist_le_pi_dist v y.1 i).trans (Metric.dist_le_diam_of_mem
    (finite_visited y l).isBounded hv (start_mem_visited y l))

/-- The estimate on one path. -/
theorem card_mul_sum_le (G : (Fin d → ℤ) → ℝ≥0∞) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) {lo hi : Fin d → ℤ}
    (hy : y.1 ∈ Finset.Icc lo hi) (K J : ℕ) {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL0 : 0 ≤ L)
    (hL : ∀ i, (hi i : ℝ) - lo i ≤ L) :
    ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd K y l, G z ≤
      ENNReal.ofReal ρ * (∑ z ∈ growBox lo hi (K + ⌈ρ⌉₊), G z * ∑ z' ∈ latticeBox K z,
          {l | z' ∈ WalkPath.visited Prod.fst y l}.indicator 1 l) +
        ENNReal.ofReal (rangeSize y l ^ (J + 1)) * ∑' z, G z * farWeight lo K J ρ L z := by
  have hD : 0 ≤ Metric.diam (WalkPath.visited Prod.fst y l) := Metric.diam_nonneg
  have hcard : ((visitedFinset y l).card : ℝ) + Metric.diam (WalkPath.visited Prod.fst y l) + 1 =
      rangeSize y l := by
    rw [rangeSize, card_visitedFinset]
    ring
  have hR1 : 1 ≤ rangeSize y l := by
    rw [← hcard]
    linarith [Nat.cast_nonneg (α := ℝ) (visitedFinset y l).card]
  have hy' := Finset.mem_Icc.1 hy
  have hnb : ∀ z ∈ rangeNbhd K y l, ∃ v ∈ WalkPath.visited Prod.fst y l,
      ∀ i, |z i - v i| ≤ (K : ℤ) := fun z hz => by
    obtain ⟨v, hv, hz⟩ := Finset.mem_biUnion.1 hz
    exact ⟨v, mem_visitedFinset.1 hv, mem_latticeBox.1 hz⟩
  have hcR : ((visitedFinset y l).card : ℝ≥0∞) =
      ENNReal.ofReal ((visitedFinset y l).card : ℝ) := (ENNReal.ofReal_natCast _).symm
  rcases lt_or_ge (rangeSize y l) ρ with h | h
  · refine le_trans ?_ le_self_add
    refine mul_le_mul' (hcR.le.trans (ENNReal.ofReal_le_ofReal (by linarith))) ?_
    have hsub : rangeNbhd K y l ⊆ growBox lo hi (K + ⌈ρ⌉₊) := fun z hz => by
      obtain ⟨v, hv, hzv⟩ := hnb z hz
      refine mem_growBox.2 fun i => ?_
      have h1 : |v i - y.1 i| ≤ (⌈ρ⌉₊ : ℤ) := by
        have h2 : |(v i : ℝ) - y.1 i| ≤ ⌈ρ⌉₊ := by
          refine (abs_sub_le_diam hv i).trans (le_trans ?_ (Nat.le_ceil ρ))
          linarith [Nat.cast_nonneg (α := ℝ) (visitedFinset y l).card]
        exact_mod_cast h2
      have h3 := abs_le.1 (hzv i)
      have h4 := abs_le.1 h1
      have h5 : lo i ≤ y.1 i := hy'.1 i
      have h6 : y.1 i ≤ hi i := hy'.2 i
      push_cast
      omega
    refine (Finset.sum_le_sum fun z hz => ?_).trans (Finset.sum_le_sum_of_subset hsub)
    obtain ⟨v, hv, hzv⟩ := hnb z hz
    have hv' : v ∈ latticeBox K z := mem_latticeBox.2 fun i => by
      rw [abs_sub_comm]
      exact hzv i
    refine le_mul_of_one_le_right' (le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun _ _ => zero_le) hv'))
    rw [Set.indicator_of_mem (show l ∈ {l | v ∈ WalkPath.visited Prod.fst y l} from hv),
      Pi.one_apply]
  · refine le_trans ?_ le_add_self
    have h1 : ((visitedFinset y l).card : ℝ≥0∞) ≤ ENNReal.ofReal (rangeSize y l) :=
      hcR.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have h2 : ∑ z ∈ rangeNbhd K y l, G z ≤
        ENNReal.ofReal (rangeSize y l ^ J) * ∑' z, G z * farWeight lo K J ρ L z := by
      refine le_trans ?_ (mul_le_mul_right (ENNReal.sum_le_tsum (rangeNbhd K y l)) _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨v, hv, hzv⟩ := hnb z hz
      set M := max ρ ((latticeSize (z - lo) : ℝ) - K - L) with hM
      have hM0 : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hMR : M ≤ rangeSize y l := by
        refine max_le h ?_
        have h3 : (latticeSize (z - lo) : ℝ) ≤
            K + L + Metric.diam (WalkPath.visited Prod.fst y l) := by
          have h0 : 0 ≤ K + L + Metric.diam (WalkPath.visited Prod.fst y l) := by
            positivity
          have h4 : latticeSize (z - lo) ≤
              ⌊(K : ℝ) + L + Metric.diam (WalkPath.visited Prod.fst y l)⌋₊ := by
            refine Finset.sup_le fun i _ => Nat.le_floor ?_
            rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
            have h5 : |(z i : ℝ) - v i| ≤ K := by exact_mod_cast hzv i
            have h6 := abs_sub_le_diam hv i
            have h7 : |(y.1 i : ℝ) - lo i| ≤ L := by
              have h8 : (lo i : ℝ) ≤ y.1 i := by exact_mod_cast hy'.1 i
              have h9 : (y.1 i : ℝ) ≤ hi i := by exact_mod_cast hy'.2 i
              rw [abs_of_nonneg (by linarith)]
              linarith [hL i]
            have h10 := abs_sub_le (z i : ℝ) (v i) (lo i)
            have h11 := abs_sub_le (v i : ℝ) (y.1 i) (lo i)
            linarith
          exact (Nat.cast_le.2 h4).trans (Nat.floor_le h0)
        linarith [Nat.cast_nonneg (α := ℝ) (visitedFinset y l).card]
      have h12 : 1 ≤ rangeSize y l ^ J * (M ^ J)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (pow_pos hM0 _)]
        exact pow_le_pow_left₀ hM0.le hMR J
      rw [farWeight, ← hM, mul_left_comm,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
      exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 h12)
    refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), pow_succ']

end HDHC.W8
