module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Proofs.Walk.StationaryCancellation.Flat

/-!
# The transfers of C10

The total of `transferCurrent` on one cell, its values on the two sides of a face, and its support.
The path from `z` to `w` changes the coordinates one after the other.
-/

public section

open Matrix

namespace HDHC

namespace CutCorrection

variable {d n : ℕ}

/-! ## The paths -/

/-- The point of the path from `z` to `w` after the first `k` coordinates have changed. -/
private def corner (z w : Fin d → ℤ) (k : ℕ) : Fin d → ℤ :=
  fun i => if (i : ℕ) < k then w i else z i

private theorem crossing_sub (z w u : Fin d → ℤ) (j : Fin d) :
    pathCrossing z w (u - Pi.single j 1) j - pathCrossing z w u j =
      (if u = corner z w (j + 1) then 1 else 0) - (if u = corner z w j then (1 : ℝ) else 0) := by
  set C : Prop := (∀ i < j, u i = w i) ∧ ∀ i > j, u i = z i with hC
  have h1 : ((∀ i < j, (u - Pi.single j 1 : Fin d → ℤ) i = w i) ∧
      ∀ i > j, (u - Pi.single j 1 : Fin d → ℤ) i = z i) ↔ C := by
    refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun i hi => ?_)
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hi.ne, sub_zero]
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hi.ne', sub_zero]
  have h2 : (u = corner z w (j + 1)) ↔ C ∧ u j = w j := by
    constructor
    · intro h
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
      · have hi' : (i : ℕ) < j := hi
        rw [h, corner, ite_eq_left (by omega)]
      · have hi' : (j : ℕ) < i := hi
        rw [h, corner, ite_eq_right (by omega)]
      · rw [h, corner, ite_eq_left (by omega)]
    · rintro ⟨⟨ha, hb⟩, hj⟩
      funext i
      rcases lt_trichotomy i j with hi | rfl | hi
      · have hi' : (i : ℕ) < j := hi
        rw [corner, ite_eq_left (by omega), ha i hi]
      · rw [corner, ite_eq_left (by omega), hj]
      · have hi' : (j : ℕ) < i := hi
        rw [corner, ite_eq_right (by omega), hb i hi]
  have h3 : (u = corner z w j) ↔ C ∧ u j = z j := by
    constructor
    · intro h
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
      · have hi' : (i : ℕ) < j := hi
        rw [h, corner, ite_eq_left hi']
      · have hi' : (j : ℕ) < i := hi
        rw [h, corner, ite_eq_right (by omega)]
      · rw [h, corner, ite_eq_right (lt_irrefl _)]
    · rintro ⟨⟨ha, hb⟩, hj⟩
      funext i
      rcases lt_trichotomy i j with hi | rfl | hi
      · have hi' : (i : ℕ) < j := hi
        rw [corner, ite_eq_left hi', ha i hi]
      · rw [corner, ite_eq_right (lt_irrefl _), hj]
      · have hi' : (j : ℕ) < i := hi
        rw [corner, ite_eq_right (by omega), hb i hi]
  have h4 : (u - Pi.single j (1 : ℤ) : Fin d → ℤ) j = u j - 1 := by simp
  simp only [pathCrossing, h1, h2, h3, h4, ← hC]
  by_cases hc : C
  · simp only [hc, ite_true, true_and]
    split_ifs <;> first | omega | norm_num
  · simp [hc]

/-- Entries minus exits of the cell `u` along the path from `z` to `w`. -/
theorem sum_crossing_sub (z w u : Fin d → ℤ) :
    ∑ j, (pathCrossing z w (u - Pi.single j 1) j - pathCrossing z w u j) =
      (if u = w then 1 else 0) - (if u = z then (1 : ℝ) else 0) := by
  simp only [crossing_sub]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if u = corner z w (k + 1) then (1 : ℝ) else 0) -
    (if u = corner z w k then 1 else 0)),
    Finset.sum_range_sub (fun k => if u = corner z w k then (1 : ℝ) else 0)]
  have h1 : corner z w d = w := funext fun i => ite_eq_left i.isLt
  have h2 : corner z w 0 = z := funext fun i => ite_eq_right (Nat.not_lt_zero _)
  rw [h1, h2]

theorem abs_sub_le_of_crossing {z w u : Fin d → ℤ} {j : Fin d} (h : pathCrossing z w u j ≠ 0)
    (i : Fin d) : |u i - z i| ≤ |w i - z i| := by
  unfold pathCrossing at h
  split_ifs at h with hC h1 h2
  all_goals first | exact absurd rfl h | skip
  all_goals
    rcases lt_trichotomy i j with hi | rfl | hi
    · rw [hC.1 i hi]
    · rw [abs_le]
      constructor <;> cases abs_cases (w i - z i) <;> omega
    · rw [hC.2 i hi, sub_self, abs_zero]
      exact abs_nonneg _

/-! ## The transfers -/

/-- The transfers are opposite on the two sides of a face. -/
theorem transferCurrent_step (q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u : Fin d → ℤ)
    (a : Terminal d n) :
    transferCurrent q (u + a.step) a.opposite = -transferCurrent q u a := by
  have h : a.opposite.dir = a.dir := rfl
  have hs : a.opposite.sign = -a.sign := by
    obtain ⟨i, p, s⟩ := a
    cases p <;> simp [Terminal.sign, Terminal.opposite]
  simp only [transferCurrent, WalkW10.glue_step, hs, h]
  ring

/-- A transfer through a terminal comes from a pair `z`, `w` with `u` near the box of `z` and
`w`. -/
theorem exists_of_transferCurrent_ne_zero {q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {u : Fin d → ℤ}
    {a : Terminal d n} (h : transferCurrent q u a ≠ 0) :
    ∃ z w, q z w ≠ 0 ∧ ∀ i, |u i - z i| ≤ |w i - z i| + 1 := by
  have h' : ∑' z, ∑' w, pathCrossing z w (glue u a).1 a.dir * q z w ≠ 0 := by
    intro h0
    exact h (by rw [transferCurrent, h0, mul_zero, neg_zero])
  obtain ⟨z, hz⟩ : ∃ z, ∑' w, pathCrossing z w (glue u a).1 a.dir * q z w ≠ 0 := by
    by_contra hc
    exact h' (by simp [not_exists_not.1 hc])
  obtain ⟨w, hw⟩ : ∃ w, pathCrossing z w (glue u a).1 a.dir * q z w ≠ 0 := by
    by_contra hc
    exact hz (by simp only [not_exists_not.1 hc, tsum_zero])
  refine ⟨z, w, right_ne_zero_of_mul hw, fun i => ?_⟩
  have h1 := abs_sub_le_of_crossing (left_ne_zero_of_mul hw) i
  have h2 : |u i - (glue u a).1 i| ≤ 1 := by
    obtain ⟨j, p, s⟩ := a
    cases p
    · simp only [glue, Bool.false_eq_true, ite_false, Pi.sub_apply, sub_sub_cancel]
      rw [Pi.single_apply]
      split_ifs <;> simp
    · simp [glue]
  have h3 := abs_sub_le (u i) ((glue u a).1 i) (z i)
  omega

/-- The sum over the terminals of one cell: what goes into `u` minus what leaves it. -/
theorem sum_transferCurrent (q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (S : Finset (Fin d → ℤ))
    (hS : ∀ z w, q z w ≠ 0 → z ∈ S ∧ w ∈ S) (u : Fin d → ℤ) (hu : u ∈ S) :
    ∑ a : Terminal d n, transferCurrent q u a = ∑ z ∈ S, q z u - ∑ w ∈ S, q u w := by
  set T : (Fin d → ℤ) → Fin d → ℝ := fun v j => ∑ z ∈ S, ∑ w ∈ S, pathCrossing z w v j * q z w
    with hT
  have hts : ∀ (v : Fin d → ℤ) (j : Fin d), ∑' z, ∑' w, pathCrossing z w v j * q z w = T v j := by
    intro v j
    have h0 : ∀ z w, z ∉ S ∨ w ∉ S → pathCrossing z w v j * q z w = 0 := by
      intro z w h
      by_cases hq : q z w = 0
      · rw [hq, mul_zero]
      exact absurd (hS z w hq) (by tauto)
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun z _ => tsum_eq_sum fun w hw => h0 z w (.inr hw)
    · intro z hz
      simp only [h0 z _ (.inl hz), tsum_zero]
  have h1 : ((3 ^ n : ℕ) : ℝ) ^ (d - 1) * contactArea d n = 1 := by
    rw [contactArea, mesh, ← mul_pow]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_pow]
  have htot : ∑ a : Terminal d n, transferCurrent q u a =
      ∑ j : Fin d, (T (u - Pi.single j 1) j - T u j) := by
    rw [WalkW10.sum_terminal_faces]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (Fintype.card ({k : Fin d // k ≠ j} → Fin (3 ^ n)) : ℝ) * contactArea d n = 1 := by
      rw [← h1]
      simp [Fintype.card_subtype_compl]
    have e : ∀ s : {k : Fin d // k ≠ j} → Fin (3 ^ n),
        transferCurrent q u (⟨j, true, s⟩ : Terminal d n) +
          transferCurrent q u (⟨j, false, s⟩ : Terminal d n) =
        contactArea d n * (T (u - Pi.single j 1) j - T u j) := by
      intro s
      simp only [transferCurrent, glue, Terminal.sign, ite_true, Bool.false_eq_true, ite_false, hts]
      ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, hc, one_mul]
  have hnet : ∑ j : Fin d, (T (u - Pi.single j 1) j - T u j) =
      ∑ z ∈ S, ∑ w ∈ S, ((if u = w then 1 else 0) - (if u = z then (1 : ℝ) else 0)) * q z w := by
    simp only [hT, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← sum_crossing_sub z w u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [htot, hnet]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · exact Finset.sum_congr rfl fun z _ => by simp [hu]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => by simp [hu]

end CutCorrection

end HDHC
