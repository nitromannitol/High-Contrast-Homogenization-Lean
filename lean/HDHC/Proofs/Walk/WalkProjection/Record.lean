module

public import HDHC.Proofs.Walk.AssemblyProjection
public import HDHC.Defs.Walk.Recording

/-!
# Functions of a record

For the projection on a walk record: the finite query set of a record and an array that is a
measurable function of the record and agrees with the sample on the query set. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

variable {Ξ I S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S] [DecidableEq I]

/-- The value at `i` of the data read, or `a₀` if `i` was not read. -/
def readAt (i : I) (a₀ : S) : (n : ℕ) → ReadData (fun _ : I => S) n → S
  | 0, _ => a₀
  | n + 1, h => if (h 0).1 = i then (h 0).2 else readAt i a₀ n (Fin.tail h)

/-- An array that is a function of the record. -/
def recordArray (a₀ : S) (w : Record Ξ (fun _ : I => S)) : I → S :=
  fun i => readAt i a₀ w.2.1 w.2.2

omit [DecidableEq I] in
theorem measurableSet_fst_eq (i : I) : MeasurableSet {e : Σ _ : I, S | e.1 = i} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
  change MeasurableSet {_y : S | j = i}
  exact MeasurableSet.const _

omit [DecidableEq I] in
theorem measurable_sigmaSnd : Measurable fun e : Σ _ : I, S => e.2 := fun _ hs =>
  MeasurableSpace.measurableSet_iInf.2 fun _ => hs

theorem measurable_readAt (i : I) (a₀ : S) :
    ∀ n, Measurable (readAt (I := I) (S := S) i a₀ n)
  | 0 => measurable_const
  | n + 1 => by
    have h0 : Measurable fun h : ReadData (fun _ : I => S) (n + 1) => h 0 :=
      measurable_pi_apply (X := fun _ : Fin (n + 1) => Σ _ : I, S) 0
    have ht : Measurable fun h : ReadData (fun _ : I => S) (n + 1) => Fin.tail h :=
      measurable_pi_iff.2 fun k =>
        measurable_pi_apply (X := fun _ : Fin (n + 1) => Σ _ : I, S) k.succ
    exact Measurable.ite (h0 (measurableSet_fst_eq i)) (measurable_sigmaSnd.comp h0)
      ((measurable_readAt i a₀ n).comp ht)

theorem measurable_recordArray (a₀ : S) :
    Measurable (recordArray (Ξ := Ξ) (I := I) a₀) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun q : Σ n, ReadData (fun _ : I => S) n => readAt i a₀ q.1 q.2 :=
    fun s hs => MeasurableSpace.measurableSet_iInf.2 fun n => measurable_readAt i a₀ n hs
  exact h.comp measurable_snd

omit [MeasurableSpace S] in
theorem readAt_eq (i : I) (a₀ : S) (x : I → S) :
    ∀ (n : ℕ) (h : ReadData (fun _ : I => S) n), (∀ k, (h k).2 = x (h k).1) →
      (∃ k, (h k).1 = i) → readAt i a₀ n h = x i
  | 0, _, _, ⟨k, _⟩ => k.elim0
  | n + 1, h, hx, ⟨k, hk⟩ => by
    rw [readAt]
    split_ifs with h0
    · rw [hx 0, h0]
    · refine readAt_eq i a₀ x n (Fin.tail h) (fun j => hx j.succ) ?_
      induction k using Fin.cases with
      | zero => exact absurd hk h0
      | succ j => exact ⟨j, hk⟩

omit [MeasurableSpace Ξ] [MeasurableSpace S] in
theorem recordArray_eq (a₀ : S) (w : Record Ξ (fun _ : I => S)) (x : I → S)
    (hx : ∀ e ∈ Set.range w.2.2, e.2 = x e.1) {i : I} (hi : i ∈ w.queried) :
    recordArray a₀ w i = x i :=
  readAt_eq i a₀ x _ _ (fun k => hx _ ⟨k, rfl⟩) hi

/-- The query set as a finite set. -/
def queriedFinset (w : Record Ξ (fun _ : I => S)) : Finset I :=
  Finset.univ.image fun k => (w.2.2 k).1

omit [MeasurableSpace Ξ] [MeasurableSpace S] in
theorem mem_queriedFinset {w : Record Ξ (fun _ : I => S)} {i : I} :
    i ∈ queriedFinset w ↔ i ∈ w.queried := by
  simp [queriedFinset, Record.queried]

theorem measurableSet_mem_queriedFinset (i : I) :
    MeasurableSet {w : Record Ξ (fun _ : I => S) | i ∈ queriedFinset w} := by
  simp only [mem_queriedFinset]
  exact measurableSet_mem_queried i

theorem measurableSet_queriedFinset_eq [Countable I] (F : Finset I) :
    MeasurableSet {w : Record Ξ (fun _ : I => S) | queriedFinset w = F} := by
  have h : {w : Record Ξ (fun _ : I => S) | queriedFinset w = F} =
      ⋂ i, {w | i ∈ queriedFinset w ↔ i ∈ F} := by
    ext w
    simp [Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ F
  · simp only [hi, iff_true]
    exact measurableSet_mem_queriedFinset i
  · simp only [hi, iff_false]
    exact (measurableSet_mem_queriedFinset i).compl

end HDHC.W8
