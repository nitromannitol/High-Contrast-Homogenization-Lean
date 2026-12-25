module

public import HDHC.Defs.Walk.Record

/-!
# A procedure from a growing list of queries

Helpers for `WalkRecord`; they do not mention walks and serve a random start as well. The lists `Q 0
ξ X <+: Q 1 ξ X <+: …` of indices depend on the seed `ξ` and the array `X` in a causal way: `Q k`
does not change if `X` changes off the indices of the earlier lists. Then there is a procedure that
reads these indices in this order. If the lists become constant, it stops, its query set consists of
the indices of the last list, and the array on the query set is a measurable function of the record.
-/

public section

open MeasureTheory

namespace HDHC

namespace WalkRecord

variable {I Ξ : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)] [MeasurableSpace Ξ]

/-- A function on a disjoint union is measurable if it is so on every part. -/
theorem measurable_of_sigma {α β : Type*} {γ : α → Type*} [∀ a, MeasurableSpace (γ a)]
    [MeasurableSpace β] {f : Sigma γ → β} (h : ∀ a, Measurable fun v => f ⟨a, v⟩) :
    Measurable f :=
  fun _ ht => MeasurableSpace.measurableSet_iInf.2 fun a => h a ht

open Classical in
/-- The array that has the values read in `h`, and those of `X₀` elsewhere. -/
@[expose] noncomputable def fill (X₀ : ∀ i, S i) : (n : ℕ) → ReadData S n → ∀ i, S i
  | 0, _ => X₀
  | n + 1, h => Function.update (fill X₀ n (Fin.init h)) (h (Fin.last n)).1 (h (Fin.last n)).2

theorem measurable_fill [Countable I] (X₀ : ∀ i, S i) (n : ℕ) : Measurable (fill X₀ n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun i => ?_
    let get : (Σ j, S j) → S i := fun s => if e : s.1 = i then e ▸ s.2 else X₀ i
    have hget : Measurable get := by
      refine measurable_of_sigma fun j => ?_
      by_cases e : j = i
      · subst e
        simp only [get, dite_true]
        exact measurable_id
      · simp only [get, dite_eq_right e]
        exact measurable_const
    have hset : MeasurableSet {s : Σ j, S j | s.1 = i} :=
      MeasurableSpace.measurableSet_iInf.2 fun j => by
        change MeasurableSet {_v : S j | j = i}
        exact MeasurableSet.const _
    have hlast : Measurable fun h : ReadData S (n + 1) => h (Fin.last n) := measurable_pi_apply _
    have hinit : Measurable fun h : ReadData S (n + 1) => Fin.init h :=
      Measurable.of_eval fun k => measurable_pi_apply _
    have heq : (fun h : ReadData S (n + 1) => fill X₀ (n + 1) h i) = fun h =>
        if (h (Fin.last n)).1 = i then get (h (Fin.last n))
        else fill X₀ n (Fin.init h) i := by
      funext h
      change Function.update (fill X₀ n (Fin.init h)) (h (Fin.last n)).1 (h (Fin.last n)).2 i = _
      generalize h (Fin.last n) = s
      obtain ⟨j, v⟩ := s
      by_cases e : j = i
      · subst e
        simp [get]
      · simp [e, Function.update_of_ne (Ne.symm e)]
    rw [heq]
    exact Measurable.ite (hlast hset) (hget.comp hlast)
      ((measurable_pi_apply i).comp (ih.comp hinit))

omit [∀ i, MeasurableSpace (S i)] in
theorem fill_apply (X₀ X : ∀ i, S i) (n : ℕ) (h : ReadData S n)
    (hX : ∀ k, (h k).2 = X (h k).1) (k : Fin n) : fill X₀ n h (h k).1 = X (h k).1 := by
  classical
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have key : ∀ i, i = (h (Fin.last n)).1 ∨ (∃ k : Fin n, (h k.castSucc).1 = i) →
        fill X₀ (n + 1) h i = X i := by
      intro i hi
      change Function.update (fill X₀ n (Fin.init h)) (h (Fin.last n)).1 (h (Fin.last n)).2 i = _
      by_cases e : i = (h (Fin.last n)).1
      · subst e
        rw [Function.update_self, hX]
      · rw [Function.update_of_ne e]
        obtain ⟨k, hk⟩ := hi.resolve_left e
        rw [← hk]
        exact ih (Fin.init h) (fun j => hX _) k
    refine key _ ?_
    induction k using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast k => exact Or.inr ⟨k, rfl⟩

variable (Q : ℕ → Ξ → (∀ i, S i) → List I)

open Classical in
/-- The query number `n`: the entry `n` of the first list that is long enough. -/
noncomputable def nextQuery (ξ : Ξ) (X : ∀ i, S i) (n : ℕ) : Option I :=
  if h : ∃ k, n < (Q k ξ X).length then (Q (Nat.find h) ξ X)[n]? else none

variable {Q}

theorem getElem?_eq_of_prefix {l l' : List I} (h : l <+: l') {n : ℕ} (hn : n < l.length) :
    l'[n]? = l[n]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hn

omit [∀ i, MeasurableSpace (S i)] [MeasurableSpace Ξ] in
theorem prefix_of_le (hpre : ∀ k ξ X, Q k ξ X <+: Q (k + 1) ξ X) {k k' : ℕ} (h : k ≤ k')
    (ξ : Ξ) (X : ∀ i, S i) : Q k ξ X <+: Q k' ξ X := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (hpre _ _ _)

omit [∀ i, MeasurableSpace (S i)] [MeasurableSpace Ξ] in
theorem nextQuery_eq (hpre : ∀ k ξ X, Q k ξ X <+: Q (k + 1) ξ X) {ξ : Ξ} {X : ∀ i, S i}
    {n k : ℕ} (h : n < (Q k ξ X).length) : nextQuery Q ξ X n = (Q k ξ X)[n]? := by
  classical
  have hex : ∃ k, n < (Q k ξ X).length := ⟨k, h⟩
  rw [nextQuery, dite_eq_left hex]
  exact (getElem?_eq_of_prefix (prefix_of_le hpre (Nat.find_min' hex h) ξ X)
    (Nat.find_spec hex)).symm

omit [∀ i, MeasurableSpace (S i)] [MeasurableSpace Ξ] in
theorem nextQuery_eq_some (hpre : ∀ k ξ X, Q k ξ X <+: Q (k + 1) ξ X) {ξ : Ξ} {X : ∀ i, S i}
    {n : ℕ} {i : I} : nextQuery Q ξ X n = some i ↔ ∃ k, (Q k ξ X)[n]? = some i := by
  constructor
  · intro h
    rw [nextQuery] at h
    split_ifs at h with hex
    exact ⟨_, h⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hk
    rw [nextQuery_eq hpre hn, hk]

omit [∀ i, MeasurableSpace (S i)] [MeasurableSpace Ξ] in
/-- The query number `n` depends only on the entries read before. -/
theorem nextQuery_congr (hpre : ∀ k ξ X, Q k ξ X <+: Q (k + 1) ξ X)
    (hcaus : ∀ k ξ X X', (∀ j < k, ∀ i ∈ Q j ξ X, X i = X' i) → Q k ξ X' = Q k ξ X)
    {ξ : Ξ} {X X' : ∀ i, S i} {n : ℕ}
    (h : ∀ j < n, ∀ i, nextQuery Q ξ X j = some i → X i = X' i) :
    nextQuery Q ξ X' n = nextQuery Q ξ X n := by
  classical
  have key : ∀ k, (∀ j < k, (Q j ξ X).length ≤ n) → Q k ξ X' = Q k ξ X := by
    intro k hk
    refine hcaus k ξ X X' fun j hj i hi => ?_
    obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem hi
    refine h p (lt_of_lt_of_le hp (hk j hj)) i ?_
    rw [nextQuery_eq hpre hp, List.getElem?_eq_getElem hp, hpi]
  by_cases hex : ∃ k, n < (Q k ξ X).length
  · have h1 := key (Nat.find hex) fun j hj => not_lt.1 (Nat.find_min hex hj)
    have h2 := Nat.find_spec hex
    rw [nextQuery_eq hpre h2, nextQuery_eq hpre (h1 ▸ h2 : n < (Q (Nat.find hex) ξ X').length),
      h1]
  · have h1 : ∀ k, Q k ξ X' = Q k ξ X := fun k =>
      key k fun j _ => not_lt.1 fun hj => hex ⟨j, hj⟩
    have hex' : ¬∃ k, n < (Q k ξ X').length := fun ⟨k, hk⟩ => hex ⟨k, h1 k ▸ hk⟩
    rw [nextQuery, nextQuery, dite_eq_right hex, dite_eq_right hex']

/-- **A procedure that reads a causal, growing list of indices.** -/
theorem exists_procedure_of_lists [Countable I] (X₀ : ∀ i, S i)
    (hpre : ∀ k ξ X, Q k ξ X <+: Q (k + 1) ξ X)
    (hcaus : ∀ k ξ X X', (∀ j < k, ∀ i ∈ Q j ξ X, X i = X' i) → Q k ξ X' = Q k ξ X)
    (hmeas : ∀ k l, MeasurableSet {p : Ξ × ∀ i, S i | Q k p.1 p.2 = l}) :
    ∃ (P : Procedure Ξ S) (arr : Record Ξ S → ∀ i, S i), Measurable arr ∧
      ∀ (ξ : Ξ) (X : ∀ i, S i) (K : ℕ), (∀ k, K ≤ k → Q k ξ X = Q K ξ X) →
        P.Stops ξ X ∧ (P.record ξ X).queried = {i | i ∈ Q K ξ X} ∧
          ∀ i ∈ Q K ξ X, arr (P.record ξ X) i = X i := by
  have hZ : ∀ (n : ℕ) (i : I),
      MeasurableSet {p : Ξ × ∀ i, S i | nextQuery Q p.1 p.2 n = some i} := by
    intro n i
    have : {p : Ξ × ∀ i, S i | nextQuery Q p.1 p.2 n = some i} =
        ⋃ (k : ℕ) (l ∈ {l : List I | l[n]? = some i}), {p | Q k p.1 p.2 = l} := by
      ext p
      simp [nextQuery_eq_some hpre]
    rw [this]
    exact .iUnion fun k => .biUnion (Set.to_countable _) fun l _ => hmeas k l
  let P : Procedure Ξ S :=
    { query := fun n ξ h => nextQuery Q ξ (fill X₀ n h) n
      measurableSet_query := fun n i =>
        (measurable_fst.prodMk ((measurable_fill X₀ n).comp measurable_snd)) (hZ n i) }
  refine ⟨P, fun w => fill X₀ w.2.1 w.2.2, ?_, fun ξ X K hK => ?_⟩
  · exact (measurable_of_sigma (f := fun d : Σ n, ReadData S n => fill X₀ d.1 d.2)
      fun n => measurable_fill X₀ n).comp measurable_snd
  set L := Q K ξ X with hL
  have hval : ∀ n, nextQuery Q ξ X n = L[n]? := by
    intro n
    by_cases hn : n < L.length
    · exact nextQuery_eq hpre hn
    · rw [List.getElem?_eq_none (not_lt.1 hn), Option.eq_none_iff_forall_ne_some]
      intro i hi
      obtain ⟨k, hk⟩ := (nextQuery_eq_some hpre).1 hi
      obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.1 hk
      have h1 : Q k ξ X <+: L := by
        have := prefix_of_le hpre (le_max_left k K) ξ X
        rwa [hK _ (le_max_right k K)] at this
      exact hn (lt_of_lt_of_le hk' h1.length_le)
  let data : (n : ℕ) → n ≤ L.length → ReadData S n := fun n hn k =>
    ⟨getElem L k.1 (lt_of_lt_of_le k.2 hn), X (getElem L k.1 (lt_of_lt_of_le k.2 hn))⟩
  have hquery : ∀ (n : ℕ) (hn : n ≤ L.length), P.query n ξ (data n hn) = L[n]? := by
    intro n hn
    rw [← hval]
    refine nextQuery_congr hpre hcaus fun j hj i hi => ?_
    rw [hval, List.getElem?_eq_getElem (lt_of_lt_of_le hj hn), Option.some_inj] at hi
    subst hi
    exact (fill_apply X₀ X n (data n hn) (fun _ => rfl) ⟨j, hj⟩).symm
  have hhist : ∀ (n : ℕ) (hn : n ≤ L.length), P.history ξ X n = some (data n hn) := by
    intro n
    induction n with
    | zero => exact fun _ => congrArg some (funext fun k => k.elim0)
    | succ n ih =>
      intro hn
      have hn' : n < L.length := hn
      rw [Procedure.history, ih hn'.le, Option.bind_some, hquery n hn'.le,
        List.getElem?_eq_getElem hn', Option.map_some, Option.some_inj]
      funext k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last]; rfl
      | cast k => rw [Fin.snoc_castSucc]; rfl
  have hstop : P.history ξ X (L.length + 1) = none := by
    rw [Procedure.history, hhist _ le_rfl, Option.bind_some, hquery _ le_rfl,
      List.getElem?_eq_none le_rfl, Option.map_none]
  have hinf : sInf {n | P.history ξ X (n + 1) = none} = L.length := by
    refine le_antisymm (Nat.sInf_le hstop) (le_csInf ⟨_, hstop⟩ fun n hn => ?_)
    by_contra hlt
    replace hn : P.history ξ X (n + 1) = none := hn
    rw [hhist (n + 1) (not_le.1 hlt)] at hn
    exact Option.some_ne_none _ hn
  have hrec : P.record ξ X = (ξ, ⟨L.length, data _ le_rfl⟩) := by
    rw [Procedure.record, hinf, hhist _ le_rfl]
    rfl
  refine ⟨⟨_, hstop⟩, ?_, fun i hi => ?_⟩
  · rw [hrec]
    ext i
    change (i ∈ Set.range fun k : Fin L.length => L[k.1]) ↔ i ∈ L
    rw [List.mem_iff_getElem]
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hi
    rw [hrec]
    exact fill_apply X₀ X _ (data _ le_rfl) (fun _ => rfl) ⟨p, hp⟩

end WalkRecord

end HDHC
