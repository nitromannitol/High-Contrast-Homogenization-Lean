module

public import HDHC.Proofs.Walk.RecordLocality.Sequences

/-!
# The array filled in from a record

Helper for the statements on records: a measurable function from records to arrays that agrees with
the array at every queried index, and elsewhere takes the values of a fixed array `x₀`. With it a
function of the values at the queried indices becomes a function of the record.
-/

@[expose] public section

open MeasureTheory

namespace HDHC.RecordW1

variable {Ξ : Type*} [MeasurableSpace Ξ] {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]

open Classical in
/-- The value of an entry of the record at the index `i`, or `a` if it has another index. -/
noncomputable def entryValue (i : I) (a : S i) (e : Σ i, S i) : S i :=
  if h : e.1 = i then h ▸ e.2 else a

open Classical in
/-- The value at `i` of the first entry with index `i` among the entries listed in `l`. -/
noncomputable def fillList (i : I) (a : S i) {n : ℕ} (h : ReadData S n) : List (Fin n) → S i
  | [] => a
  | k :: l => if (h k).1 = i then entryValue i a (h k) else fillList i a h l

/-- The array that has the values of the record at the queried indices and the values of `x₀`
elsewhere. -/
noncomputable def fill (x₀ : ∀ i, S i) (w : Record Ξ S) : ∀ i, S i := fun i =>
  fillList i (x₀ i) w.2.2 (List.finRange w.2.1)

theorem measurable_entryValue (i : I) (a : S i) : Measurable (entryValue i a) := by
  refine measurable_of_sigma fun j => ?_
  by_cases h : j = i
  · subst h
    have : (fun b : S j => entryValue j a ⟨j, b⟩) = id := funext fun b => by simp [entryValue]
    rw [this]
    exact measurable_id
  · simp only [entryValue, h, dite_false]
    exact measurable_const

theorem measurableSet_index_eq (i : I) {n : ℕ} (k : Fin n) :
    MeasurableSet {h : ReadData S n | (h k).1 = i} := by
  have he : MeasurableSet {e : Σ i, S i | e.1 = i} := by
    refine measurableSet_of_sigma fun j => ?_
    by_cases h : j = i <;> simp [h]
  exact (measurable_pi_apply (X := fun _ : Fin n => Σ i, S i) k) he

theorem measurable_fillList (i : I) (a : S i) {n : ℕ} :
    ∀ l : List (Fin n), Measurable fun h : ReadData S n => fillList i a h l
  | [] => measurable_const
  | k :: l => by
    classical
    exact Measurable.ite (measurableSet_index_eq i k)
      ((measurable_entryValue i a).comp (measurable_pi_apply k)) (measurable_fillList i a l)

theorem measurable_fill (x₀ : ∀ i, S i) : Measurable (fill (Ξ := Ξ) x₀) := by
  refine Measurable.of_eval fun i => ?_
  have : Measurable fun q : Σ n, ReadData S n => fillList i (x₀ i) q.2 (List.finRange q.1) :=
    measurable_of_sigma fun n => measurable_fillList i (x₀ i) (List.finRange n)
  exact this.comp measurable_snd

omit [∀ i, MeasurableSpace (S i)] in
theorem fillList_eq_of_mem (i : I) (a : S i) {n : ℕ} {h : ReadData S n} {x : ∀ i, S i}
    (hx : ∀ k, (h k).2 = x (h k).1) :
    ∀ l : List (Fin n), (∃ k ∈ l, (h k).1 = i) → fillList i a h l = x i
  | [], hl => by simp at hl
  | k :: l, hl => by
    classical
    by_cases hk : (h k).1 = i
    · have hv := hx k
      subst hk
      simpa [fillList, entryValue] using hv
    · rw [fillList, ite_eq_right hk]
      refine fillList_eq_of_mem i a hx l ?_
      obtain ⟨k', hk', hi⟩ := hl
      rcases List.mem_cons.1 hk' with rfl | h'
      · exact absurd hi hk
      · exact ⟨k', h', hi⟩

omit [MeasurableSpace Ξ] [∀ i, MeasurableSpace (S i)] in
theorem fill_eq_of_mem_queried (x₀ x : ∀ i, S i) {w : Record Ξ S}
    (hx : ∀ e ∈ Set.range w.2.2, e.2 = x e.1) {i : I} (hi : i ∈ w.queried) :
    fill x₀ w i = x i := by
  obtain ⟨k, hk⟩ := hi
  exact fillList_eq_of_mem i (x₀ i) (fun k => hx _ ⟨k, rfl⟩) _ ⟨k, List.mem_finRange k, hk⟩

/-- On the queried indices the filled array of the record of `x` is `x`. -/
theorem fill_record (P : Procedure Ξ S) (x₀ x : ∀ i, S i) (ξ : Ξ) {i : I}
    (hi : i ∈ (P.record ξ x).queried) : fill x₀ (P.record ξ x) i = x i :=
  fill_eq_of_mem_queried x₀ x (record_data P ξ x) hi

end HDHC.RecordW1
