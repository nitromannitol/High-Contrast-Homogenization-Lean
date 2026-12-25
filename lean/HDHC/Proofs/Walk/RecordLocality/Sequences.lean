module

public import HDHC.Defs.Walk.Record

/-!
# Procedures described by their sequences of queries

Helper for `RecordLocality.Stmt`, used by the other statements on records. A run of a procedure is
described by the sequence `z` of the queried indices and the values `v` read there: the events
`QuerySeq` and `EndsSeq` involve only the seed and the values, and the history and the record are
read off.
-/

@[expose] public section

open MeasureTheory

namespace HDHC.RecordW1

variable {Ξ : Type*} [MeasurableSpace Ξ] {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]

/-! ## Measurability on sigma types -/

theorem measurable_sigmaMk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)] (a : α) :
    Measurable (Sigma.mk a : β a → Sigma β) :=
  fun _ h => MeasurableSpace.measurableSet_iInf.1 h a

theorem measurable_of_sigma {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    {γ : Type*} [MeasurableSpace γ] {f : Sigma β → γ}
    (hf : ∀ a, Measurable fun b => f ⟨a, b⟩) : Measurable f :=
  fun _ h => MeasurableSpace.measurableSet_iInf.2 fun a => hf a h

theorem measurableSet_of_sigma {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    {s : Set (Sigma β)} (hs : ∀ a, MeasurableSet (Sigma.mk a ⁻¹' s)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_iInf.2 hs

/-- A function that agrees on countably many measurable pieces with measurable functions, and off
these pieces with one more, is measurable. -/
theorem measurable_of_countable_pieces {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable ι] {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) {f f₀ : α → β} {g : ι → α → β}
    (hg : ∀ i, Measurable (g i)) (hf₀ : Measurable f₀) (h₁ : ∀ i, ∀ a ∈ A i, f a = g i a)
    (h₀ : ∀ a, (∀ i, a ∉ A i) → f a = f₀ a) : Measurable f := by
  intro T hT
  have : f ⁻¹' T = (⋃ i, A i ∩ g i ⁻¹' T) ∪ ((⋃ i, A i)ᶜ ∩ f₀ ⁻¹' T) := by
    ext a
    by_cases ha : ∃ i, a ∈ A i
    · obtain ⟨i, hi⟩ := ha
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff]
      constructor
      · exact fun h => Or.inl ⟨i, hi, h₁ i a hi ▸ h⟩
      · rintro (⟨j, hj, h⟩ | ⟨h, -⟩)
        · rwa [h₁ j a hj]
        · exact absurd ⟨i, hi⟩ h
    · have ha' := not_exists.1 ha
      simp [ha', h₀ a ha']
  rw [this]
  exact (MeasurableSet.iUnion fun i => (hA i).inter (hg i hT)).union
    ((MeasurableSet.iUnion hA).compl.inter (hf₀ hT))

theorem measurable_restrictTo (A : Set I) : Measurable (restrictTo (S := S) A) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : I)

/-! ## Sequences of queries -/

/-- The read data for the indices `z` with the values `v`. -/
def readSeq {n : ℕ} (z : Fin n → I) (v : ∀ k, S (z k)) : ReadData S n := fun k => ⟨z k, v k⟩

/-- The first `n` queries are `z`, if the values read are `v`. -/
def QuerySeq (P : Procedure Ξ S) : (n : ℕ) → (z : Fin n → I) → Ξ → (∀ k, S (z k)) → Prop
  | 0, _, _, _ => True
  | n + 1, z, ξ, v => QuerySeq P n (Fin.init z) ξ (fun k => v k.castSucc) ∧
      P.query n ξ (readSeq (Fin.init z) fun k => v k.castSucc) = some (z (Fin.last n))

/-- The queries are exactly `z`: after them the procedure stops. -/
def EndsSeq (P : Procedure Ξ S) {n : ℕ} (z : Fin n → I) (ξ : Ξ) (v : ∀ k, S (z k)) : Prop :=
  QuerySeq P n z ξ v ∧ P.query n ξ (readSeq z v) = none

theorem measurable_readSeq {n : ℕ} (z : Fin n → I) : Measurable (readSeq (S := S) z) :=
  Measurable.of_eval fun k => (measurable_sigmaMk (z k)).comp (measurable_pi_apply k)

theorem measurableSet_query_none [Countable I] (P : Procedure Ξ S) (n : ℕ) :
    MeasurableSet {p : Ξ × ReadData S n | P.query n p.1 p.2 = none} := by
  have : {p : Ξ × ReadData S n | P.query n p.1 p.2 = none} =
      (⋃ i, {p | P.query n p.1 p.2 = some i})ᶜ := by
    ext p
    simp [Option.eq_none_iff_forall_ne_some]
  rw [this]
  exact (MeasurableSet.iUnion fun i => P.measurableSet_query n i).compl

theorem measurableSet_querySeq (P : Procedure Ξ S) : ∀ (n : ℕ) (z : Fin n → I),
    MeasurableSet {q : Ξ × ∀ k, S (z k) | QuerySeq P n z q.1 q.2}
  | 0, _ => by simp [QuerySeq]
  | n + 1, z => by
    have hv : Measurable fun q : Ξ × ∀ k, S (z k) =>
        (q.1, fun k : Fin n => q.2 k.castSucc) :=
      measurable_fst.prodMk (Measurable.of_eval fun k =>
        (measurable_pi_apply k.castSucc).comp measurable_snd)
    exact (hv (measurableSet_querySeq P n (Fin.init z))).inter
      (((measurable_fst.prodMk ((measurable_readSeq (Fin.init z)).comp measurable_snd)).comp hv)
        (P.measurableSet_query n (z (Fin.last n))))

theorem measurableSet_endsSeq [Countable I] (P : Procedure Ξ S) {n : ℕ} (z : Fin n → I) :
    MeasurableSet {q : Ξ × ∀ k, S (z k) | EndsSeq P z q.1 q.2} :=
  (measurableSet_querySeq P n z).inter
    ((measurable_fst.prodMk ((measurable_readSeq z).comp measurable_snd))
      (measurableSet_query_none P n))

/-! ## History and record -/

theorem history_eq_some_iff (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) :
    ∀ (n : ℕ) (h : ReadData S n), P.history ξ x n = some h ↔
      ∃ z : Fin n → I, QuerySeq P n z ξ (fun k => x (z k)) ∧ h = readSeq z (fun k => x (z k))
  | 0, h => by
    constructor
    · intro _
      exact ⟨Fin.elim0, trivial, funext fun k => k.elim0⟩
    · intro _
      exact congrArg some (funext fun k => k.elim0)
  | n + 1, h => by
    have hsnoc : ∀ (z : Fin n → I) (i : I),
        readSeq (S := S) (Fin.snoc z i) (fun k => x ((Fin.snoc z i : Fin (n + 1) → I) k)) =
          Fin.snoc (α := fun _ => Σ i, S i) (readSeq z fun k => x (z k)) ⟨i, x i⟩ := fun z i =>
      Fin.comp_snoc (fun i => (⟨i, x i⟩ : Σ i, S i)) z i
    simp only [Procedure.history, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      history_eq_some_iff P ξ x n]
    constructor
    · rintro ⟨h', ⟨z, hz, rfl⟩, i, hi, rfl⟩
      refine ⟨Fin.snoc z i, ?_, (hsnoc z i).symm⟩
      have key : ∀ w : Fin (n + 1) → I, Fin.init w = z → w (Fin.last n) = i →
          QuerySeq P (n + 1) w ξ (fun k => x (w k)) := by
        rintro w rfl rfl
        exact ⟨hz, hi⟩
      exact key _ (Fin.init_snoc _ _) (Fin.snoc_last _ _)
    · rintro ⟨z, ⟨hz, hi⟩, rfl⟩
      refine ⟨_, ⟨Fin.init z, hz, rfl⟩, z (Fin.last n), hi, ?_⟩
      have := hsnoc (Fin.init z) (z (Fin.last n))
      rw [Fin.snoc_init_self] at this
      exact this.symm

theorem history_add_eq_none (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) {m : ℕ}
    (h : P.history ξ x m = none) : ∀ k, P.history ξ x (m + k) = none
  | 0 => h
  | k + 1 => by
    change (P.history ξ x (m + k)).bind _ = none
    rw [history_add_eq_none P ξ x h k]
    rfl

theorem history_succ_eq_none_of_endsSeq {P : Procedure Ξ S} {ξ : Ξ} {x : ∀ i, S i} {n : ℕ}
    {z : Fin n → I} (h : EndsSeq P z ξ fun k => x (z k)) : P.history ξ x (n + 1) = none := by
  change (P.history ξ x n).bind _ = none
  rw [(history_eq_some_iff P ξ x n _).2 ⟨z, h.1, rfl⟩, Option.bind_some, h.2]
  rfl

theorem record_of_endsSeq {P : Procedure Ξ S} {ξ : Ξ} {x : ∀ i, S i} {n : ℕ} {z : Fin n → I}
    (h : EndsSeq P z ξ fun k => x (z k)) :
    P.record ξ x = (ξ, ⟨n, readSeq z fun k => x (z k)⟩) := by
  have hn : P.history ξ x n = some (readSeq z fun k => x (z k)) :=
    (history_eq_some_iff P ξ x n _).2 ⟨z, h.1, rfl⟩
  have hinf : sInf {m | P.history ξ x (m + 1) = none} = n := by
    refine IsLeast.csInf_eq ⟨history_succ_eq_none_of_endsSeq h, fun m hm => ?_⟩
    by_contra hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n by omega)
    have := history_add_eq_none P ξ x hm k
    rw [← hk, hn] at this
    exact Option.some_ne_none _ this
  unfold Procedure.record
  rw [hinf, hn]
  rfl

theorem stops_iff_exists_endsSeq (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) :
    P.Stops ξ x ↔ ∃ (n : ℕ) (z : Fin n → I), EndsSeq P z ξ fun k => x (z k) := by
  classical
  constructor
  · intro hs
    have hn := Nat.find_spec hs
    set n := Nat.find hs with hndef
    have hne : P.history ξ x n ≠ none := by
      intro h0
      rcases Nat.eq_zero_or_eq_succ_pred n with h | h
      · rw [h] at h0
        exact Option.some_ne_none _ h0
      · exact Nat.find_min hs (show n.pred < Nat.find hs by omega) (h ▸ h0)
    obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨z, hz, rfl⟩ := (history_eq_some_iff P ξ x n h).1 hh
    refine ⟨n, z, hz, ?_⟩
    change (P.history ξ x n).bind _ = none at hn
    rw [hh, Option.bind_some, Option.map_eq_none_iff] at hn
    exact hn
  · rintro ⟨n, z, h⟩
    exact ⟨n, history_succ_eq_none_of_endsSeq h⟩

theorem record_of_not_stops {P : Procedure Ξ S} {ξ : Ξ} {x : ∀ i, S i} (h : ¬P.Stops ξ x) :
    P.record ξ x = (ξ, ⟨0, Fin.elim0⟩) := by
  have : {m | P.history ξ x (m + 1) = none} = ∅ :=
    Set.eq_empty_of_forall_notMem fun m hm => h ⟨m, hm⟩
  unfold Procedure.record
  rw [this, Nat.sInf_empty]
  rfl

/-- The values in a record are the values of the array. -/
theorem record_data (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) :
    ∀ e ∈ Set.range (P.record ξ x).2.2, e.2 = x e.1 := by
  by_cases h : P.Stops ξ x
  · obtain ⟨n, z, hz⟩ := (stops_iff_exists_endsSeq P ξ x).1 h
    rw [record_of_endsSeq hz]
    rintro e ⟨k, rfl⟩
    rfl
  · rw [record_of_not_stops h]
    rintro e ⟨k, -⟩
    exact k.elim0

theorem record_fst (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) : (P.record ξ x).1 = ξ := rfl

/-- A stopping procedure does not see the array off its queries. -/
theorem stops_and_record_eq_of_eqOn {P : Procedure Ξ S} {ξ : Ξ} {x x' : ∀ i, S i}
    (h : P.Stops ξ x) (hx : ∀ i ∈ (P.record ξ x).queried, x i = x' i) :
    P.Stops ξ x' ∧ P.record ξ x' = P.record ξ x := by
  obtain ⟨n, z, hz⟩ := (stops_iff_exists_endsSeq P ξ x).1 h
  rw [record_of_endsSeq hz] at hx ⊢
  have hv : (fun k => x (z k)) = fun k => x' (z k) := funext fun k => hx _ ⟨k, rfl⟩
  rw [hv] at hz ⊢
  exact ⟨(stops_iff_exists_endsSeq P ξ x').2 ⟨n, z, hz⟩, record_of_endsSeq hz⟩

/-! ## Measurability of the record -/

theorem measurableSet_stops [Countable I] (P : Procedure Ξ S) :
    MeasurableSet {p : Ξ × ∀ i, S i | P.Stops p.1 p.2} := by
  have : {p : Ξ × ∀ i, S i | P.Stops p.1 p.2} =
      ⋃ c : Σ n, Fin n → I, {p | EndsSeq P c.2 p.1 fun k => p.2 (c.2 k)} := by
    ext p
    simp [stops_iff_exists_endsSeq, Sigma.exists]
  rw [this]
  refine MeasurableSet.iUnion fun c => ?_
  exact (measurable_fst.prodMk (Measurable.of_eval fun k =>
    (measurable_pi_apply (c.2 k)).comp measurable_snd)) (measurableSet_endsSeq P c.2)

theorem measurable_recordMap [Countable I] (P : Procedure Ξ S) : Measurable P.recordMap := by
  have hv : ∀ c : Σ n, Fin n → I, Measurable fun p : Ξ × ∀ i, S i =>
      (p.1, fun k => p.2 (c.2 k)) := fun c =>
    measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply (c.2 k)).comp measurable_snd)
  refine measurable_of_countable_pieces
    (A := fun c : Σ n, Fin n → I => {p : Ξ × ∀ i, S i | EndsSeq P c.2 p.1 fun k => p.2 (c.2 k)})
    (g := fun c p => (p.1, ⟨c.1, readSeq c.2 fun k => p.2 (c.2 k)⟩))
    (f₀ := fun p => (p.1, ⟨0, Fin.elim0⟩))
    (fun c => hv c (measurableSet_endsSeq P c.2)) (fun c => ?_)
    (measurable_fst.prodMk measurable_const) (fun c p hp => record_of_endsSeq hp)
    fun p hp => record_of_not_stops fun h => ?_
  · exact measurable_fst.prodMk ((measurable_sigmaMk c.1).comp
      ((measurable_readSeq c.2).comp (measurable_snd.comp (hv c))))
  · obtain ⟨n, z, hz⟩ := (stops_iff_exists_endsSeq P p.1 p.2).1 h
    exact hp ⟨n, z⟩ hz

theorem measurableSet_mem_queried (i : I) :
    MeasurableSet {w : Record Ξ S | i ∈ w.queried} := by
  let : MeasurableSpace I := ⊤
  have hfst : Measurable (Sigma.fst : (Σ i, S i) → I) :=
    measurable_of_sigma fun _ => measurable_const
  have hn : MeasurableSet {q : Σ n, ReadData S n | ∃ k, (q.2 k).1 = i} := by
    refine measurableSet_of_sigma fun n => ?_
    have : Sigma.mk n ⁻¹' {q : Σ n, ReadData S n | ∃ k, (q.2 k).1 = i} =
        ⋃ k : Fin n, (fun h : ReadData S n => (h k).1) ⁻¹' {i} := by
      ext h
      simp
    rw [this]
    exact MeasurableSet.iUnion fun k =>
      (hfst.comp (measurable_pi_apply k)) (show MeasurableSet ({i} : Set I) from trivial)
  exact measurable_snd hn

theorem measurableSet_queried_eq [Countable I] (s : Set I) :
    MeasurableSet {w : Record Ξ S | w.queried = s} := by
  classical
  have : {w : Record Ξ S | w.queried = s} =
      ⋂ i, {w | i ∈ w.queried ↔ i ∈ s} := by
    ext w
    simp [Set.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ s
  · simp only [hi, iff_true]
    exact measurableSet_mem_queried i
  · simp only [hi, iff_false]
    exact (measurableSet_mem_queried i).compl

end HDHC.RecordW1
