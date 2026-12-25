module

public import HDHC.Proofs.Three.AdaptiveProjection.Increments
public import HDHC.Proofs.Walk.RecordLocality.Sequences

/-!
# The indices that a procedure reads for the first time

Helpers for `AdaptiveProjection.Stmt`. `reads P A ξ n x` lists the first `n` distinct indices of `A`
that the procedure `P` queries, in the order of their first query; it follows the procedure only as
long as the data used lie on the indices already listed. With `n = |A|` this is a reading in the
sense of `IsReading`, for every seed, also where the procedure does not stop or leaves `A`. If it
stops with all queries in `A`, the list consists of the query set.
-/

@[expose] public section

open MeasureTheory

namespace HDHC.AdaptiveProjection

open RecordW1

variable {Ξ : Type*} [MeasurableSpace Ξ] {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  (P : Procedure Ξ S) (A : Finset I) (ξ : Ξ)

/-- `i` is the next new index after the indices of `l`. -/
def IsNext (x : ∀ i, S i) (l : List I) (i : I) : Prop :=
  i ∉ l ∧ i ∈ A ∧ ∃ (n : ℕ) (z : Fin n → I), QuerySeq P n z ξ (fun k => x (z k)) ∧
    (∀ k, z k ∈ l) ∧ P.query n ξ (readSeq z fun k => x (z k)) = some i

open Classical in
/-- The next new index, if there is one. -/
noncomputable def nextIndex (x : ∀ i, S i) (l : List I) : Option I :=
  if h : ∃ i, IsNext P A ξ x l i then some h.choose else none

/-- The first `n` new indices. -/
noncomputable def reads (x : ∀ i, S i) : ℕ → List I
  | 0 => []
  | n + 1 => reads x n ++ (nextIndex P A ξ x (reads x n)).toList

variable {P A ξ} {x x' : ∀ i, S i}

theorem querySeq_unique {n : ℕ} {z z' : Fin n → I} (h : QuerySeq P n z ξ fun k => x (z k))
    (h' : QuerySeq P n z' ξ fun k => x (z' k)) : z = z' := by
  have e := (history_eq_some_iff P ξ x n _).2 ⟨z, h, rfl⟩
  rw [(history_eq_some_iff P ξ x n _).2 ⟨z', h', rfl⟩, Option.some_inj] at e
  exact funext fun k => (congrArg Sigma.fst (congrFun e k)).symm

/-- A sequence of queries begins with all shorter ones. -/
theorem querySeq_castLE {m : ℕ} {z : Fin m → I} (h : QuerySeq P m z ξ fun k => x (z k))
    {n : ℕ} (hn : n < m) :
    QuerySeq P n (fun k => z (Fin.castLE hn.le k)) ξ (fun k => x (z (Fin.castLE hn.le k))) ∧
      P.query n ξ (readSeq (fun k => z (Fin.castLE hn.le k))
        fun k => x (z (Fin.castLE hn.le k))) = some (z ⟨n, hn⟩) := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
    · exact ih (z := Fin.init z) h1 hlt
    · exact ⟨h1, h2⟩

theorem IsNext.unique {l : List I} {i j : I} (hi : IsNext P A ξ x l i)
    (hj : IsNext P A ξ x l j) : i = j := by
  obtain ⟨hil, -, n, z, hz, hzl, hq⟩ := hi
  obtain ⟨hjl, -, m, w, hw, hwl, hq'⟩ := hj
  -- a shorter run cannot be followed by an index that the longer one has not listed
  have key : ∀ (n m : ℕ) (z : Fin n → I) (w : Fin m → I) (i : I), n < m →
      (QuerySeq P n z ξ fun k => x (z k)) → (QuerySeq P m w ξ fun k => x (w k)) →
      P.query n ξ (readSeq z fun k => x (z k)) = some i → (∀ k, w k ∈ l) → i ∈ l := by
    intro n m z w i hnm hz hw hq hwl
    obtain ⟨h1, h2⟩ := querySeq_castLE hw hnm
    obtain rfl := querySeq_unique hz h1
    rw [hq, Option.some_inj] at h2
    exact h2 ▸ hwl _
  rcases lt_trichotomy n m with h | rfl | h
  · exact absurd (key n m z w i h hz hw hq hwl) hil
  · obtain rfl := querySeq_unique hz hw
    exact Option.some_inj.1 (hq.symm.trans hq')
  · exact absurd (key m n w z j h hw hz hq' hzl) hjl

theorem nextIndex_eq_some {l : List I} {i : I} :
    nextIndex P A ξ x l = some i ↔ IsNext P A ξ x l i := by
  unfold nextIndex
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun hi => h.choose_spec.unique hi⟩
  · exact ⟨fun e => (by cases e), fun hi => absurd ⟨i, hi⟩ h⟩

theorem nextIndex_congr {l : List I} (h : ∀ j ∈ l, x j = x' j) :
    nextIndex P A ξ x' l = nextIndex P A ξ x l := by
  have key : ∀ i, IsNext P A ξ x' l i ↔ IsNext P A ξ x l i := by
    intro i
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun n =>
      exists_congr fun z => ?_
    have hv : (∀ k, z k ∈ l) → (fun k => x' (z k)) = fun k => x (z k) := fun hz =>
      funext fun k => (h _ (hz k)).symm
    exact ⟨fun ⟨h1, h2, h3⟩ => by rw [hv h2] at h1 h3; exact ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => by rw [← hv h2] at h1 h3; exact ⟨h1, h2, h3⟩⟩
  refine Option.ext fun i => ?_
  rw [nextIndex_eq_some, nextIndex_eq_some, key]

theorem reads_congr (n : ℕ) (h : ∀ j ∈ reads P A ξ x n, x j = x' j) :
    reads P A ξ x' n = reads P A ξ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' : ∀ j ∈ reads P A ξ x n, x j = x' j := fun j hj => h j (List.mem_append_left _ hj)
    rw [reads, reads, ih h', nextIndex_congr h']

theorem reads_next (n : ℕ) {l : List I} {i : I} (h : ∀ j ∈ l, x j = x' j)
    (hp : l ++ [i] <+: reads P A ξ x n) : l ++ [i] <+: reads P A ξ x' n := by
  induction n with
  | zero => simp [reads] at hp
  | succ n ih =>
    have mono : ∀ y : ∀ i, S i, reads P A ξ y n <+: reads P A ξ y (n + 1) := fun y =>
      List.prefix_append _ _
    rw [reads] at hp
    cases hs : nextIndex P A ξ x (reads P A ξ x n) with
    | none =>
      rw [hs, Option.toList_none, List.append_nil] at hp
      exact (ih hp).trans (mono x')
    | some j =>
      rw [hs, Option.toList_some] at hp
      rcases List.prefix_concat_iff.1 hp with e | hp'
      · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
        have hx : ∀ k ∈ reads P A ξ x n, x k = x' k := fun k hk => h k (e1 ▸ hk)
        have : reads P A ξ x' (n + 1) = reads P A ξ x (n + 1) := by
          rw [reads, reads, reads_congr n hx, nextIndex_congr hx]
        rw [this, reads, hs, e]
        exact List.prefix_rfl
      · exact (ih hp').trans (mono x')

theorem mem_of_mem_reads {n : ℕ} {i : I} (h : i ∈ reads P A ξ x n) : i ∈ A := by
  induction n with
  | zero => simp [reads] at h
  | succ n ih =>
    rw [reads, List.mem_append, Option.mem_toList] at h
    rcases h with h | h
    exacts [ih h, (nextIndex_eq_some.1 h).2.1]

theorem nodup_reads (n : ℕ) : (reads P A ξ x n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [reads]
    cases hs : nextIndex P A ξ x (reads P A ξ x n) with
    | none => simpa using ih
    | some i =>
      refine List.nodup_append.2 ⟨ih, by simp, fun a ha b hb e => ?_⟩
      rw [Option.toList_some, List.mem_singleton] at hb
      exact (nextIndex_eq_some.1 hs).1 (hb ▸ e ▸ ha)

variable (P A ξ) in
theorem isReading_reads : IsReading A fun x => reads P A ξ x A.card :=
  ⟨fun _ => nodup_reads _, fun _ _ h => mem_of_mem_reads h, fun _ _ h => reads_congr _ h,
    fun _ _ _ _ h => reads_next _ h⟩

/-- A procedure that stops with all queries in `A` has listed exactly its query set. -/
theorem toFinset_reads [DecidableEq I] (hs : P.Stops ξ x)
    (hA : (P.record ξ x).queried ⊆ (A : Set I)) :
    ((reads P A ξ x A.card).toFinset : Set I) = (P.record ξ x).queried := by
  obtain ⟨n, z, hz⟩ := (stops_iff_exists_endsSeq P ξ x).1 hs
  have hq : (P.record ξ x).queried = Set.range z := by
    rw [record_of_endsSeq hz]
    rfl
  rw [hq] at hA ⊢
  -- no index off the query set is listed
  have sub : ∀ (l : List I) (i : I), nextIndex P A ξ x l = some i → i ∈ Set.range z := by
    intro l i hi
    obtain ⟨-, -, m, w, hw, -, hwq⟩ := nextIndex_eq_some.1 hi
    rcases lt_trichotomy m n with h | rfl | h
    · obtain ⟨h1, h2⟩ := querySeq_castLE hz.1 h
      obtain rfl := querySeq_unique hw h1
      rw [hwq, Option.some_inj] at h2
      exact ⟨_, h2.symm⟩
    · obtain rfl := querySeq_unique hw hz.1
      rw [hz.2] at hwq
      cases hwq
    · obtain ⟨h1, h2⟩ := querySeq_castLE hw h
      obtain rfl := querySeq_unique hz.1 h1
      rw [hz.2] at h2
      cases h2
  have sub' : ∀ m, ∀ i ∈ reads P A ξ x m, i ∈ Set.range z := by
    intro m
    induction m with
    | zero => simp [reads]
    | succ m ih =>
      intro i hi
      rw [reads, List.mem_append, Option.mem_toList] at hi
      exacts [hi.elim (ih i) (sub _ i)]
  -- if nothing new is found, the whole query set is listed
  have all : ∀ l : List I, nextIndex P A ξ x l = none → ∀ k, z k ∈ l := by
    intro l hl
    by_contra h
    push Not at h
    obtain ⟨k, hk, hmin⟩ := (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).has_min
      {k | z k ∉ l} h
    obtain ⟨h1, h2⟩ := querySeq_castLE hz.1 k.2
    have : IsNext P A ξ x l (z k) :=
      ⟨hk, hA ⟨k, rfl⟩, k.1, _, h1, fun j => by
        by_contra hj
        exact hmin (Fin.castLE k.2.le j) hj j.2, h2⟩
    rw [nextIndex_eq_some.2 this] at hl
    cases hl
  have grow : ∀ m, (∀ k, z k ∈ reads P A ξ x m) ∨ (reads P A ξ x m).length = m := by
    intro m
    induction m with
    | zero => exact Or.inr rfl
    | succ m ih =>
      rcases ih with h | h
      · exact Or.inl fun k => List.mem_append_left _ (h k)
      cases hn : nextIndex P A ξ x (reads P A ξ x m) with
      | none => exact Or.inl fun k => List.mem_append_left _ (all _ hn k)
      | some i => exact Or.inr (by simp [reads, hn, h])
  apply Set.Subset.antisymm
  · exact fun i hi => sub' _ i (List.mem_toFinset.1 hi)
  rintro _ ⟨k, rfl⟩
  rcases grow A.card with h | h
  · exact List.mem_toFinset.2 (h k)
  have hsub : (reads P A ξ x A.card).toFinset ⊆ A := fun i hi =>
    mem_of_mem_reads (List.mem_toFinset.1 hi)
  have : (reads P A ξ x A.card).toFinset = A :=
    Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup (nodup_reads _), h])
  rw [this]
  exact hA ⟨k, rfl⟩

/-! ## Measurability in the seed and the array -/

theorem measurableSet_isNext [Countable I] (l : List I) (i : I) :
    MeasurableSet {p : Ξ × ∀ i, S i | IsNext P A p.1 p.2 l i} := by
  have : {p : Ξ × ∀ i, S i | IsNext P A p.1 p.2 l i} =
      {_p | i ∉ l ∧ i ∈ A} ∩ ⋃ (n : ℕ) (z : Fin n → I),
        {p | QuerySeq P n z p.1 (fun k => p.2 (z k)) ∧ (∀ k, z k ∈ l) ∧
          P.query n p.1 (readSeq z fun k => p.2 (z k)) = some i} := by
    ext p
    simp [IsNext, and_assoc]
  rw [this]
  refine (MeasurableSet.const _).inter (.iUnion fun n => .iUnion fun z => ?_)
  have hv : Measurable fun p : Ξ × ∀ i, S i => (p.1, fun k => p.2 (z k)) :=
    measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply (z k)).comp measurable_snd)
  exact (hv (measurableSet_querySeq P n z)).inter ((MeasurableSet.const _).inter
    (((measurable_fst.prodMk ((measurable_readSeq z).comp measurable_snd)).comp hv)
      (P.measurableSet_query n i)))

theorem measurableSet_nextIndex [Countable I] (l : List I) (o : Option I) :
    MeasurableSet {p : Ξ × ∀ i, S i | nextIndex P A p.1 p.2 l = o} := by
  have h : ∀ i, MeasurableSet {p : Ξ × ∀ i, S i | nextIndex P A p.1 p.2 l = some i} := by
    intro i
    simp only [nextIndex_eq_some]
    exact measurableSet_isNext l i
  cases o with
  | some i => exact h i
  | none =>
    have : {p : Ξ × ∀ i, S i | nextIndex P A p.1 p.2 l = none} =
        (⋃ i, {p | nextIndex P A p.1 p.2 l = some i})ᶜ := by
      ext p
      simp [Option.eq_none_iff_forall_ne_some]
    rw [this]
    exact (MeasurableSet.iUnion h).compl

theorem measurableSet_reads [Countable I] (n : ℕ) (l : List I) :
    MeasurableSet {p : Ξ × ∀ i, S i | reads P A p.1 p.2 n = l} := by
  induction n generalizing l with
  | zero => exact MeasurableSet.const ([] = l)
  | succ n ih =>
    have : {p : Ξ × ∀ i, S i | reads P A p.1 p.2 (n + 1) = l} =
        ⋃ (m : List I) (o : Option I) (_ : m ++ o.toList = l),
          {p | reads P A p.1 p.2 n = m} ∩ {p | nextIndex P A p.1 p.2 m = o} := by
      ext p
      simp only [reads, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · exact fun h => ⟨_, _, h, rfl, rfl⟩
      · rintro ⟨m, o, h, rfl, rfl⟩
        exact h
    rw [this]
    exact .iUnion fun m => .iUnion fun o => .iUnion fun _ =>
      (ih m).inter (measurableSet_nextIndex m o)

end HDHC.AdaptiveProjection
