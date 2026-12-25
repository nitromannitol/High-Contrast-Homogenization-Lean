module

public import HDHC.Statements.Exterior.BlockCount
public import HDHC.Proofs.Exterior.BlockCount.Means
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The variance from the projections on one block

Target `BlockCount.Stmt`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.X10

section Comb

variable {J : Type} [DecidableEq J]

/-- The squared norm of the term `S` of the Hoeffding decomposition, by inclusion-exclusion. -/
@[expose] noncomputable def hv (e : Finset J → ℝ) (S : Finset J) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card + T.card) * e T

/-- Möbius inversion. -/
theorem sum_hv (e : Finset J → ℝ) (D : Finset J) : ∑ S ∈ D.powerset, hv e S = e D := by
  induction D using Finset.induction_on generalizing e with
  | empty => simp [hv]
  | insert a D ha ih =>
    have h : ∀ S ∈ D.powerset, hv e (insert a S) = hv (fun T => e (insert a T)) S - hv e S := by
      intro S hS
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
      rw [hv, Finset.sum_powerset_insert haS, hv, hv, Finset.card_insert_of_notMem haS, add_comm,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.card_insert_of_notMem fun h => haS (Finset.mem_powerset.1 hT h)]
        ring
      · exact Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_powerset_insert ha, Finset.sum_congr rfl h, Finset.sum_sub_distrib, ih, ih]
    ring

theorem alt_inter (e : Finset J → ℝ) {S T : Finset J} (hT : T ⊆ S) (hne : T ≠ S) :
    ∑ T' ∈ S.powerset, (-1 : ℝ) ^ (S.card + T'.card) * e (T ∩ T') = 0 := by
  obtain ⟨a, haS, haT⟩ := Finset.exists_of_ssubset (hT.ssubset_of_ne hne)
  obtain ⟨S', haS', rfl⟩ : ∃ S', a ∉ S' ∧ insert a S' = S :=
    ⟨S.erase a, Finset.notMem_erase a S, Finset.insert_erase haS⟩
  rw [Finset.sum_powerset_insert haS', ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T' hT' => ?_
  rw [Finset.card_insert_of_notMem (s := T') fun h => haS' (Finset.mem_powerset.1 hT' h),
    Finset.inter_insert_of_notMem haT]
  ring

variable [Fintype J]

/-- The probability of the set `D` that omits each index with probability `q`. -/
@[expose] noncomputable def wt (q : ℝ) (D : Finset J) : ℝ :=
  (∏ _i ∈ D, (1 - q)) * ∏ _i ∈ Finset.univ \ D, q

theorem sum_wt (q : ℝ) : ∑ D : Finset J, wt q D = 1 := by
  have := Finset.prod_add (fun _ : J => 1 - q) (fun _ => q) Finset.univ
  simp only [sub_add_cancel, Finset.prod_const_one, Finset.powerset_univ] at this
  exact this.symm

theorem sum_wt_single (q : ℝ) {S : Finset J} {j : J} (hj : j ∈ S) :
    ∑ D : Finset J, (if j ∉ D ∧ S ⊆ insert j D then wt q D else 0) =
      q * (1 - q) ^ (S.card - 1) := by
  have h := Finset.prod_add (fun i : J => if i = j then 0 else 1 - q)
    (fun i => if i = j then q else if i ∈ S then 0 else q) Finset.univ
  rw [Finset.powerset_univ] at h
  have h1 : ∀ D : Finset J, (if j ∉ D ∧ S ⊆ insert j D then wt q D else 0) =
      (∏ i ∈ D, if i = j then 0 else 1 - q) *
        ∏ i ∈ Finset.univ \ D, if i = j then q else if i ∈ S then 0 else q := by
    intro D
    split_ifs with hD
    · rw [wt]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ j := fun h' => hD.1 (h' ▸ hi)
          simp [hne]
      · refine Finset.prod_congr rfl fun i hi => ?_
        split_ifs with h1 h2
        · rfl
        · rcases Finset.mem_insert.1 (hD.2 h2) with h | h
          exacts [absurd h h1, absurd h (Finset.mem_sdiff.1 hi).2]
        · rfl
    · by_cases hjD : j ∈ D
      · rw [Finset.prod_eq_zero (i := j) (s := D) hjD (by simp), zero_mul]
      · obtain ⟨i, hiS, hi⟩ := Finset.not_subset.1 fun h => hD ⟨hjD, h⟩
        rw [Finset.mem_insert, not_or] at hi
        rw [Finset.prod_eq_zero (i := i) (s := Finset.univ \ D) (by simp [hi.2])
          (by simp [hi.1, hiS]), mul_zero]
  rw [Finset.sum_congr rfl fun D _ => h1 D, ← h]
  have h2 : ∀ i : J, ((if i = j then 0 else 1 - q) +
      if i = j then q else if i ∈ S then 0 else q) =
        if i ∈ S then (if i = j then q else 1 - q) else 1 := by
    intro i
    by_cases h1 : i = j
    · subst h1; simp [hj]
    · by_cases h2 : i ∈ S <;> simp [h1, h2]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_mem, Finset.univ_inter,
    ← Finset.mul_prod_erase S _ hj, ite_eq_left rfl, ← Finset.card_erase_of_mem hj]
  congr 1
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)

/-- The mean over the random set. -/
theorem sum_wt_diff (q : ℝ) (e : Finset J → ℝ) :
    ∑ D : Finset J, wt q D * ∑ j ∈ Dᶜ, (e (insert j D) - e D) =
      ∑ S : Finset J, hv e S * (S.card * (q * (1 - q) ^ (S.card - 1))) := by
  have h1 : ∀ (D : Finset J) (j : J), j ∉ D → e (insert j D) - e D =
      ∑ S : Finset J, if j ∈ S ∧ S ⊆ insert j D then hv e S else 0 := by
    intro D j hj
    rw [← sum_hv e (insert j D), ← sum_hv e D,
      ← Finset.sum_sdiff (Finset.powerset_mono.2 (Finset.subset_insert j D)), add_sub_cancel_right,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, fun h' => hj (h' h.1)⟩⟩
    by_contra hjS
    exact h.2 ((Finset.subset_insert_iff_of_notMem hjS).1 h.1)
  have h2 : ∀ D : Finset J, wt q D * ∑ j ∈ Dᶜ, (e (insert j D) - e D) =
      ∑ S : Finset J, ∑ j ∈ S, hv e S * if j ∉ D ∧ S ⊆ insert j D then wt q D else 0 := by
    intro D
    rw [Finset.sum_congr rfl fun j hj => h1 D j (Finset.mem_compl.1 hj), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Dᶜ (· ∈ S),
      ← Finset.sum_filter_add_sum_filter_not S (· ∈ Dᶜ)]
    congr 1
    · refine Finset.sum_congr (by ext; simp [and_comm]) fun j hj => ?_
      have hj1 := (Finset.mem_filter.1 hj)
      have hjD : j ∉ D := Finset.mem_compl.1 hj1.2
      by_cases h : S ⊆ insert j D <;> simp [h, hj1.1, hjD, mul_comm]
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j hj
        have := (Finset.mem_filter.1 hj).2
        simp only [Finset.mem_compl, not_not] at this
        simp [this]
      · intro j hj
        simp [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl fun D _ => h2 D, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j hj => sum_wt_single q hj, Finset.sum_const, nsmul_eq_mul]

/-- The numerical bound `m q (1 - q)^(m-1) ≥ 1/8` for `q = 1 / (2 k')`, `k' ≤ m < 2 k'`. -/
theorem band_bound {k m : ℕ} (hk : 1 ≤ k) (h1 : k ≤ m) (h2 : m < 2 * k) :
    (1 : ℝ) / 8 ≤ m * (1 / (2 * k) * (1 - 1 / (2 * k)) ^ (m - 1)) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set n : ℝ := 2 * k with hn
  have hn2 : 2 ≤ n := by linarith
  have hq0 : 0 ≤ 1 - 1 / n := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hq1 : 1 - 1 / n ≤ 1 := by
    have : 0 ≤ 1 / n := by positivity
    linarith
  have hA : (1 - 1 / n) ^ (2 * k - 1) ≤ (1 - 1 / n) ^ (m - 1) :=
    pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hB : (1 : ℝ) / 4 ≤ (1 - 1 / n) ^ (2 * k - 1) := by
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hinv : (1 - 1 / n) * (1 + 1 / (n - 1)) = 1 := by
      have : n - 1 ≠ 0 := by linarith
      have : n ≠ 0 := by linarith
      field_simp
      ring
    have hexp : (1 + 1 / (n - 1)) ^ (2 * k - 1) ≤ 4 := by
      have h3 : (1 + 1 / (n - 1)) ^ (2 * k - 1) ≤ Real.exp (1 / (n - 1)) ^ (2 * k - 1) := by
        refine pow_le_pow_left₀ ?_ (by linarith [Real.add_one_le_exp (1 / (n - 1))]) _
        have : 0 ≤ 1 / (n - 1) := div_nonneg zero_le_one (by linarith)
        linarith
      rw [← Real.exp_nat_mul, hcast, mul_one_div_cancel (by linarith)] at h3
      linarith [Real.exp_one_lt_d9]
    have h4 : (1 - 1 / n) ^ (2 * k - 1) * (1 + 1 / (n - 1)) ^ (2 * k - 1) = 1 := by
      rw [← mul_pow, hinv, one_pow]
    have h5 : 0 ≤ (1 - 1 / n) ^ (2 * k - 1) := pow_nonneg hq0 _
    nlinarith
  have hm : (1 : ℝ) / 2 ≤ m * (1 / n) := by
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    have : (k : ℝ) ≤ m := by exact_mod_cast h1
    linarith
  rw [← mul_assoc]
  nlinarith

/-- The combinatorial form of E51. -/
theorem count_real (e : Finset J → ℝ) (hv0 : ∀ S, 0 ≤ hv e S) {P : ℝ}
    (hP : ∀ D : Finset J, ∑ j ∈ Dᶜ, (e (insert j D) - e D) ≤ P) :
    e Finset.univ - e ∅ ≤ (Nat.log 2 (Fintype.card J) + 1) * (8 * P) := by
  have hband : ∀ l : ℕ, ∑ S : Finset J with S ≠ ∅ ∧ Nat.log 2 S.card = l, hv e S ≤ 8 * P := by
    intro l
    have hk : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    set q : ℝ := 1 / (2 * (2 ^ l : ℕ)) with hq
    have hk1 : (1 : ℝ) ≤ (2 ^ l : ℕ) := by exact_mod_cast hk
    have hq0 : 0 ≤ q := by positivity
    have hq1 : 0 ≤ 1 - q := by
      rw [sub_nonneg, hq, div_le_one (by linarith)]; linarith
    have hw : ∀ D : Finset J, 0 ≤ wt q D := fun D =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => hq1) (Finset.prod_nonneg fun _ _ => hq0)
    have h1 : ∑ D : Finset J, wt q D * ∑ j ∈ Dᶜ, (e (insert j D) - e D) ≤ P := by
      calc _ ≤ ∑ D : Finset J, wt q D * P :=
            Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hP D) (hw D)
        _ = P := by rw [← Finset.sum_mul, sum_wt, one_mul]
    rw [sum_wt_diff] at h1
    have h2 : ∑ S : Finset J with S ≠ ∅ ∧ Nat.log 2 S.card = l, hv e S * (1 / 8) ≤
        ∑ S : Finset J, hv e S * (S.card * (q * (1 - q) ^ (S.card - 1))) := by
      refine (Finset.sum_le_sum fun S hS => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => ?_)
      · obtain ⟨hne, hl⟩ := (Finset.mem_filter.1 hS).2
        have hc : S.card ≠ 0 := fun h => hne (Finset.card_eq_zero.1 h)
        refine mul_le_mul_of_nonneg_left (band_bound hk ?_ ?_) (hv0 S)
        · rw [← hl]; exact Nat.pow_log_le_self 2 hc
        · rw [← hl, mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      · exact mul_nonneg (hv0 S) (by positivity)
    rw [← Finset.sum_mul] at h2
    linarith
  have h3 : e Finset.univ - e ∅ = ∑ S : Finset J with S ≠ ∅, hv e S := by
    rw [← sum_hv e Finset.univ, Finset.powerset_univ, Finset.filter_ne',
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset J))]
    simp [hv]
  have h4 : ∑ S : Finset J with S ≠ ∅, hv e S =
      ∑ l ∈ Finset.range (Nat.log 2 (Fintype.card J) + 1),
        ∑ S : Finset J with S ≠ ∅ ∧ Nat.log 2 S.card = l, hv e S := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Nat.log 2 (Fintype.card J) + 1))
      (g := fun S : Finset J => Nat.log 2 S.card)]
    · simp only [Finset.filter_filter]
    · intro S _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_le_univ S)))
  rw [h3, h4]
  refine (Finset.sum_le_sum fun l _ => hband l).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

end Comb

variable {I J : Type} {S : I → Type} [∀ i, MeasurableSpace (S i)] [DecidableEq J] [Fintype J]
  {b : I → J} {Q : Measure (∀ i, S i)} [IsProbabilityMeasure Q]

/-- `hv` is the squared norm of a term of the Hoeffding decomposition. -/
theorem hv_en_nonneg (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) (A : Finset J) :
    0 ≤ hv (en b Q G) A := by
  have hm : ∀ T, MemLp (blockMean b Q T G) 2 Q := fun T => memLp_blockMean hb T hGm hG
  have key : ∫ x, (∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card + T.card) * blockMean b Q T G x) *
      (∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card + T.card) * blockMean b Q T G x) ∂Q =
        hv (en b Q G) A := by
    have hi : ∀ T T' : Finset J, Integrable (fun x => (-1 : ℝ) ^ (A.card + T.card) *
        blockMean b Q T G x * ((-1 : ℝ) ^ (A.card + T'.card) * blockMean b Q T' G x)) Q :=
      fun T T' => ((hm T).const_mul _).integrable_mul ((hm T').const_mul _)
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun T _ => integrable_finsetSum _ fun T' _ => hi T T']
    have h1 : ∀ T ∈ A.powerset, ∫ x, ∑ T' ∈ A.powerset, (-1 : ℝ) ^ (A.card + T.card) *
        blockMean b Q T G x * ((-1 : ℝ) ^ (A.card + T'.card) * blockMean b Q T' G x) ∂Q =
        (-1 : ℝ) ^ (A.card + T.card) *
          ∑ T' ∈ A.powerset, (-1 : ℝ) ^ (A.card + T'.card) * en b Q G (T ∩ T') := by
      intro T _
      rw [integral_finsetSum _ fun T' _ => hi T T', Finset.mul_sum]
      refine Finset.sum_congr rfl fun T' _ => ?_
      rw [en, ← integral_blockMean_mul hb T T' hGm hGm hG hG, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_single_of_mem A (Finset.mem_powerset_self A)]
    · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, hv]
      exact Finset.sum_congr rfl fun T hT => by
        rw [Finset.inter_eq_right.2 (Finset.mem_powerset.1 hT)]
    · intro T hT hne
      rw [alt_inter _ (Finset.mem_powerset.1 hT) hne, mul_zero]
  rw [← key]
  exact integral_nonneg fun x => mul_self_nonneg _

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `BlockCount.Stmt`. -/
theorem BlockCount.proof : BlockCount.Stmt := by
  intro I J _ _ _ S _ near b Q _ hbl G hGm hG P hP
  have hb := hbl.independent
  have hC : 0 < 8 * (2 + Real.logb 2 (Fintype.card J)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with h | h
    · simp [h]
    · have : 0 ≤ Real.logb 2 (Fintype.card J) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
      linarith
  rcases eq_or_ne P ∞ with rfl | hPt
  · rw [ENNReal.mul_top (by simpa using hC)]
    exact le_top
  have hmono : ∀ (D : Finset J) (j : J), 0 ≤ en b Q G (insert j D) - en b Q G D := by
    intro D j
    rw [← integral_blockPart_sq hb D hGm hG j]
    exact integral_nonneg fun x => sq_nonneg _
  have hreal : ∀ D : Finset J, ∑ j ∈ Dᶜ, (en b Q G (insert j D) - en b Q G D) ≤ P.toReal := by
    intro D
    have h := hP D
    simp only [blockSum, lintegral_blockPart_sq hb D hGm hG] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hmono D j] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hPt).1 h
  have hmain := count_real (en b Q G) (hv_en_nonneg hb hGm hG) hreal
  have hvar : variance G Q = en b Q G Finset.univ - en b Q G ∅ := by
    rw [variance_eq_sub hG]
    simp [en, blockMean, merge_univ, merge_empty, sq]
  have hlog : (Nat.log 2 (Fintype.card J) : ℝ) ≤ 1 + Real.logb 2 (Fintype.card J) := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with h | h
    · simp [h]
    · have := Real.natLog_le_logb (Fintype.card J) 2
      push_cast at this
      linarith
  rw [← ofReal_variance hG, ← ENNReal.ofReal_toReal hPt, ← ENNReal.ofReal_mul hC.le, hvar]
  refine ENNReal.ofReal_le_ofReal (hmain.trans ?_)
  have := mul_le_mul_of_nonneg_right hlog (ENNReal.toReal_nonneg (a := P))
  nlinarith

end HDHC
