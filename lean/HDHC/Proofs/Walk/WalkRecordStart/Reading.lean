module

public import HDHC.Proofs.Walk.WalkRecord.Stream

/-!
# Procedures that read a list computed on the way

Helpers for `WalkRecordStart.Stmt`. `ReadOn l₀ f` says that the list `f X` of indices can be read
from left to right: its entry `n` depends on the array `X` only through the entries before it (and
through `l₀`). Such a list, if it is measurable in the seed, is the list of queries of a procedure
(`exists_procedure_of_readOn`, by `WalkRecord.exists_procedure_of_lists`).
-/

@[expose] public section

open MeasureTheory

namespace HDHC.WalkRecordStart

variable {I : Type*} {S : I → Type*}

/-- The entry `n` of `f X` depends on the array only through `l₀` and the entries before it. -/
def ReadOn (l₀ : List I) (f : (∀ i, S i) → List I) : Prop :=
  ∀ X X' n, (∀ i ∈ l₀, X i = X' i) → (∀ i ∈ (f X).take n, X i = X' i) →
    (f X').take (n + 1) = (f X).take (n + 1)

theorem ReadOn.const (l₀ l : List I) : ReadOn (S := S) l₀ fun _ => l := fun _ _ _ _ _ => rfl

/-- A fixed list first, then a list that may use the values read there. -/
theorem ReadOn.append {l₀ l : List I} {g : (∀ i, S i) → List I} (h : ReadOn (l₀ ++ l) g) :
    ReadOn l₀ fun X => l ++ g X := by
  intro X X' n h0 hn
  rcases Nat.lt_or_ge n l.length with hl | hl
  · rw [List.take_append_of_le_length hl, List.take_append_of_le_length hl]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    have e : ∀ Y, (l ++ g Y).take (l.length + m) = l ++ (g Y).take m := fun Y => by
      rw [List.take_length_add_append]
    have e' : ∀ Y, (l ++ g Y).take (l.length + m + 1) = l ++ (g Y).take (m + 1) := fun Y => by
      rw [Nat.add_assoc, List.take_length_add_append]
    rw [e', e']
    rw [e] at hn
    rw [h X X' m (fun i hi => ?_) fun i hi => hn i (List.mem_append_right _ hi)]
    rcases List.mem_append.1 hi with hi | hi
    exacts [h0 i hi, hn i (List.mem_append_left _ hi)]

/-- A branch on a choice that is determined by the values on `l₀`. -/
theorem ReadOn.branch {A : Type*} {l₀ : List I} {c : (∀ i, S i) → Option A}
    (hc : ∀ X X', (∀ i ∈ l₀, X i = X' i) → c X = c X')
    {g : (∀ i, S i) → Option A → (∀ i, S i) → List I}
    (hg0 : ∀ X X' a, (∀ i ∈ l₀, X i = X' i) → g X a = g X' a)
    (hg : ∀ X₀ a, ReadOn l₀ (g X₀ a)) : ReadOn l₀ fun X => g X (c X) X := by
  intro X X' n h0 hn
  beta_reduce
  rw [← hc X X' h0, ← hg0 X X' _ h0]
  exact hg X (c X) X X' n h0 hn

/-- A list that can be read does not change if the array changes off its entries. -/
theorem ReadOn.eq {f : (∀ i, S i) → List I} (h : ReadOn [] f) {X X' : ∀ i, S i}
    (hX : ∀ i ∈ f X, X i = X' i) : f X' = f X := by
  have := h X X' (f X).length (by simp) (by simpa using hX)
  rw [List.take_of_length_le (Nat.le_succ _)] at this
  have h2 : ((f X').take ((f X).length + 1)).length = (f X).length := by rw [this]
  rw [List.length_take] at h2
  rwa [List.take_of_length_le (by omega)] at this

/-- **The procedure that reads a list.** It stops, it queries the entries of the list, and the
array on these entries is a measurable function of its record. -/
theorem exists_procedure_of_readOn [∀ i, MeasurableSpace (S i)] [Countable I] {Ξ : Type*}
    [MeasurableSpace Ξ] (X₀ : ∀ i, S i) {f : Ξ → (∀ i, S i) → List I}
    (hf : ∀ ξ, ReadOn [] (f ξ)) (hm : ∀ l, MeasurableSet {p : Ξ × ∀ i, S i | f p.1 p.2 = l}) :
    ∃ (P : Procedure Ξ S) (arr : Record Ξ S → ∀ i, S i), Measurable arr ∧
      ∀ ξ X, P.Stops ξ X ∧ (P.record ξ X).queried = {i | i ∈ f ξ X} ∧
        ∀ i ∈ f ξ X, arr (P.record ξ X) i = X i := by
  obtain ⟨P, arr, harr, h⟩ := WalkRecord.exists_procedure_of_lists
    (Q := fun k ξ X => (f ξ X).take k) X₀
    (fun k ξ X => by
      have : ((f ξ X).take (k + 1)).take k = (f ξ X).take k := by
        rw [List.take_take, Nat.min_eq_left k.le_succ]
      exact this ▸ List.take_prefix _ _)
    (fun k ξ X X' hk => by
      induction k with
      | zero => rfl
      | succ n ih =>
        refine hf ξ X X' n (by simp) fun i hi => hk n n.lt_succ_self i hi)
    (fun k l => by
      have : {p : Ξ × ∀ i, S i | (f p.1 p.2).take k = l} =
          ⋃ l' : {l' : List I // l'.take k = l}, {p | f p.1 p.2 = l'} := by
        ext p
        simp
      rw [this]
      exact .iUnion fun l' => hm l')
  refine ⟨P, arr, harr, fun ξ X => ?_⟩
  have := h ξ X (f ξ X).length fun k hk => by
    rw [List.take_of_length_le hk, List.take_of_length_le le_rfl]
  rwa [List.take_of_length_le le_rfl] at this

end HDHC.WalkRecordStart
