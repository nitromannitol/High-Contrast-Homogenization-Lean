module

public import HDHC.Defs.Walk.Chain
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The walk as a sequence of moves

Helpers for `WalkRecord`. A walk with several lifetimes is run move by move: a move is a step of the
walk, or `none`, the end of the current lifetime. The moves are drawn with a sampler from the
weights at the current position and a sequence of seeds. Nothing here depends on how the number of
lifetimes and the start are chosen, so it also serves a random start.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

namespace WalkRecord

variable {ι V U : Type*}

/-- The number of lifetimes that are not finished, the position, the steps of the current lifetime
and the finished lifetimes. -/
abbrev RunState (ι V : Type*) :=
  ℕ × V × List (WalkStep ι V) × List (List (WalkStep ι V))

/-- The state at the start `x` with `q` lifetimes. -/
def initState (q : ℕ) (x : V) : RunState ι V := (q, x, [], [])

/-- One move. After the last lifetime nothing changes. -/
def nextState (s : RunState ι V) (m : Option (WalkStep ι V)) : RunState ι V :=
  if s.1 = 0 then s else
    match m with
    | none => (s.1 - 1, s.2.1, [], s.2.2.2 ++ [s.2.2.1])
    | some a => (s.1, a.2, s.2.2.1 ++ [a], s.2.2.2)

/-- All steps made so far. -/
def doneSteps (s : RunState ι V) : List (WalkStep ι V) := s.2.2.2.flatten ++ s.2.2.1

theorem nextState_of_zero {s : RunState ι V} (h : s.1 = 0) (m) : nextState s m = s := by
  simp [nextState, h]

theorem doneSteps_prefix (s : RunState ι V) (m) : doneSteps s <+: doneSteps (nextState s m) := by
  unfold nextState
  split_ifs
  · exact List.prefix_rfl
  · cases m with
    | none => simp [doneSteps]
    | some a => simp only [doneSteps, ← List.append_assoc]; exact List.prefix_append _ _

theorem endpoint_append (x : V) (l l' : List (WalkStep ι V)) :
    WalkPath.endpoint x (l ++ l') = WalkPath.endpoint (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact ih a.2

theorem endpoint_mem_positions (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint x l ∈ WalkPath.positions x l := by
  induction l generalizing x with
  | nil => exact List.mem_singleton_self x
  | cons a l ih => exact List.mem_cons_of_mem _ (ih a.2)

/-- The position of a state is the end of its steps. -/
theorem endpoint_nextState {x : V} {s : RunState ι V}
    (h : WalkPath.endpoint x (doneSteps s) = s.2.1) (m) :
    WalkPath.endpoint x (doneSteps (nextState s m)) = (nextState s m).2.1 := by
  unfold nextState
  split_ifs
  · exact h
  · cases m with
    | none => simpa [doneSteps] using h
    | some a =>
      simp only [doneSteps, ← List.append_assoc]
      rw [endpoint_append]
      rfl

/-! ## Given moves -/

/-- The state after the moves `ms`. -/
def runMoves (s : RunState ι V) (ms : List (Option (WalkStep ι V))) : RunState ι V :=
  ms.foldl nextState s

/-- The moves of the lifetimes `L`. -/
def movesOf (L : List (List (WalkStep ι V))) : List (Option (WalkStep ι V)) :=
  L.flatMap fun l => l.map some ++ [none]

theorem runMoves_map_some {r : ℕ} (hr : r ≠ 0) (y : V) (cur l : List (WalkStep ι V))
    (done : List (List (WalkStep ι V))) :
    runMoves (r, y, cur, done) (l.map some) = (r, WalkPath.endpoint y l, cur ++ l, done) := by
  induction l generalizing y cur with
  | nil => simp [runMoves, WalkPath.endpoint]
  | cons a l ih =>
    have h : nextState (r, y, cur, done) (some a) = (r, a.2, cur ++ [a], done) := by
      simp [nextState, hr]
    rw [List.map_cons, runMoves, List.foldl_cons, h, ← runMoves, ih]
    simp [WalkPath.endpoint]

/-- The moves of `q` lifetimes `L` end them all. -/
theorem runMoves_movesOf (x : V) (L done : List (List (WalkStep ι V))) :
    runMoves (L.length, x, [], done) (movesOf L) =
      (0, WalkPath.endpoint x L.flatten, [], done ++ L) := by
  induction L generalizing x done with
  | nil => simp [runMoves, movesOf, WalkPath.endpoint]
  | cons l L ih =>
    have h0 : (l :: L).length ≠ 0 := by simp
    have h : runMoves ((l :: L).length, x, [], done) (l.map some ++ [none]) =
        (L.length, WalkPath.endpoint x l, [], done ++ [l]) := by
      rw [runMoves, List.foldl_append]
      change runMoves (runMoves _ _) _ = _
      rw [runMoves_map_some h0]
      simp [runMoves, nextState]
    have h' : movesOf (l :: L) = (l.map some ++ [none]) ++ movesOf L := by
      simp [movesOf]
    rw [h', runMoves, List.foldl_append]
    change runMoves (runMoves _ _) _ = _
    rw [h, ih]
    simp [endpoint_append]

/-! ## Moves drawn from seeds -/

variable (smp : (Option (WalkStep ι V) → ℝ≥0∞) → U → Option (WalkStep ι V))

/-- The state after `n` moves that are drawn from the weights `w` with the seeds `u`. -/
def stateAt (w : V → Option (WalkStep ι V) → ℝ≥0∞) (s : RunState ι V) (u : ℕ → U) :
    ℕ → RunState ι V
  | 0 => s
  | n + 1 => nextState (stateAt w s u n) (smp (w (stateAt w s u n).2.1) (u n))

theorem stateAt_shift (w) (s : RunState ι V) (u : ℕ → U) (n : ℕ) :
    stateAt smp w s u (n + 1) =
      stateAt smp w (nextState s (smp (w s.2.1) (u 0))) (fun j => u (j + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stateAt, ih]; rfl

/-- The seeds `u` produce the moves `ms`. -/
def Follows (w : V → Option (WalkStep ι V) → ℝ≥0∞) :
    RunState ι V → List (Option (WalkStep ι V)) → (ℕ → U) → Prop
  | _, [], _ => True
  | s, m :: ms, u => smp (w s.2.1) (u 0) = m ∧ Follows w (nextState s m) ms fun j => u (j + 1)

theorem stateAt_of_follows {w} {s : RunState ι V} {ms} {u : ℕ → U} (h : Follows smp w s ms u) :
    stateAt smp w s u ms.length = runMoves s ms := by
  induction ms generalizing s u with
  | nil => rfl
  | cons m ms ih =>
    rw [List.length_cons, stateAt_shift, h.1]
    exact ih h.2

/-- The seeds with which the move `j` of `ms` is drawn. -/
def moveSet (w : V → Option (WalkStep ι V) → ℝ≥0∞) :
    RunState ι V → List (Option (WalkStep ι V)) → ℕ → Set U
  | _, [], _ => Set.univ
  | s, m :: _, 0 => {v | smp (w s.2.1) v = m}
  | s, m :: ms, j + 1 => moveSet w (nextState s m) ms j

/-- `Follows` is a condition on each seed separately. -/
theorem follows_iff {w} {s : RunState ι V} {ms} {u : ℕ → U} :
    Follows smp w s ms u ↔ ∀ j < ms.length, u j ∈ moveSet smp w s ms j := by
  induction ms generalizing s u with
  | nil => simp [Follows]
  | cons m ms ih =>
    rw [Follows, ih, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero => exact h0
      | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      exact ⟨h 0 (Nat.succ_pos _), fun j hj => h (j + 1) (Nat.succ_lt_succ hj)⟩

/-- The product of the weights of the moves. -/
noncomputable def movesWeight (w : V → Option (WalkStep ι V) → ℝ≥0∞) :
    RunState ι V → List (Option (WalkStep ι V)) → ℝ≥0∞
  | _, [] => 1
  | s, m :: ms => w s.2.1 m * movesWeight w (nextState s m) ms

/-! ## Measurability and locality -/

variable [MeasurableSpace U]

theorem measurableSet_moveSet
    (hsmp : ∀ a, MeasurableSet {q : (Option (WalkStep ι V) → ℝ≥0∞) × U | smp q.1 q.2 = a})
    (w) (s : RunState ι V) (ms) (j : ℕ) : MeasurableSet (moveSet smp w s ms j) := by
  induction ms generalizing s j with
  | nil => exact MeasurableSet.univ
  | cons m ms ih =>
    cases j with
    | zero => exact measurable_prodMk_left (x := w s.2.1) (hsmp m)
    | succ j => exact ih _ _

theorem prod_measure_moveSet (μ : Measure U) {w}
    (hlaw : ∀ y m, μ {v | smp (w y) v = m} = w y m) (s : RunState ι V) (ms) :
    ∏ j ∈ Finset.range ms.length, μ (moveSet smp w s ms j) = movesWeight w s ms := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [List.length_cons, Finset.prod_range_succ', mul_comm, movesWeight]
    exact congrArg₂ (· * ·) (hlaw _ _) (ih _)

/-- The states are measurable functions of the seeds and of a parameter `z` of the weights and of
the initial state. -/
theorem measurableSet_stateAt [Countable ι] [Countable V] {Z : Type*} [MeasurableSpace Z]
    (hsmp : ∀ a, MeasurableSet {q : (Option (WalkStep ι V) → ℝ≥0∞) × U | smp q.1 q.2 = a})
    {w : Z → V → Option (WalkStep ι V) → ℝ≥0∞} (hw : ∀ y m, Measurable fun z => w z y m)
    {s : Z → RunState ι V} (hs : ∀ t, MeasurableSet {z | s z = t})
    {u : Z → ℕ → U} (hu : ∀ j, Measurable fun z => u z j) (n : ℕ) (t : RunState ι V) :
    MeasurableSet {z | stateAt smp (w z) (s z) (u z) n = t} := by
  induction n generalizing t with
  | zero => exact hs t
  | succ n ih =>
    have h : {z | stateAt smp (w z) (s z) (u z) (n + 1) = t} =
        ⋃ (t' : RunState ι V) (m ∈ {m | nextState t' m = t}),
          {z | stateAt smp (w z) (s z) (u z) n = t'} ∩ {z | smp (w z t'.2.1) (u z n) = m} := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro hz
        exact ⟨_, _, hz, rfl, rfl⟩
      · rintro ⟨t', m, hm, h1, h2⟩
        change nextState _ _ = t
        rw [h1, h2]
        exact hm
    rw [h]
    refine .iUnion fun t' => .biUnion (Set.to_countable _) fun m _ => (ih t').inter ?_
    exact ((Measurable.of_eval fun m => hw t'.2.1 m).prodMk (hu n)) (hsmp m)

omit [MeasurableSpace U] in
/-- The states depend on the weights only at the positions that were visited. -/
theorem stateAt_congr {w w' : V → Option (WalkStep ι V) → ℝ≥0∞} {x : V} {s : RunState ι V}
    {u : ℕ → U} (hx : WalkPath.endpoint x (doneSteps s) = s.2.1) (n : ℕ)
    (h : ∀ j < n, ∀ y ∈ WalkPath.positions x (doneSteps (stateAt smp w s u j)), w' y = w y) :
    stateAt smp w' s u n = stateAt smp w s u n := by
  have hend : ∀ j, WalkPath.endpoint x (doneSteps (stateAt smp w s u j)) =
      (stateAt smp w s u j).2.1 := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih => exact endpoint_nextState ih _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt, stateAt, ih fun j hj => h j (hj.trans n.lt_succ_self),
      h n n.lt_succ_self _ (hend n ▸ endpoint_mem_positions _ _)]

omit [MeasurableSpace U] in
theorem stateAt_of_zero {w} {s : RunState ι V} {u : ℕ → U} {K : ℕ}
    (hK : (stateAt smp w s u K).1 = 0) {n : ℕ} (hn : K ≤ n) :
    stateAt smp w s u n = stateAt smp w s u K := by
  induction hn with
  | refl => rfl
  | step _ ih => rw [stateAt, ih, nextState_of_zero hK]

open Classical in
/-- The finished lifetimes, if the walk ends; `[]` otherwise. -/
noncomputable def output (w : V → Option (WalkStep ι V) → ℝ≥0∞) (s : RunState ι V) (u : ℕ → U) :
    List (List (WalkStep ι V)) :=
  if h : ∃ n, (stateAt smp w s u n).1 = 0 then (stateAt smp w s u (Nat.find h)).2.2.2 else []

omit [MeasurableSpace U] in
theorem output_eq {w} {s : RunState ι V} {u : ℕ → U} {K : ℕ} (hK : (stateAt smp w s u K).1 = 0) :
    output smp w s u = (stateAt smp w s u K).2.2.2 := by
  classical
  have h : ∃ n, (stateAt smp w s u n).1 = 0 := ⟨K, hK⟩
  rw [output, dite_eq_left h, stateAt_of_zero smp (Nat.find_spec h) (Nat.find_min' h hK)]

theorem measurableSet_output [Countable ι] [Countable V] {Z : Type*} [MeasurableSpace Z]
    (hsmp : ∀ a, MeasurableSet {q : (Option (WalkStep ι V) → ℝ≥0∞) × U | smp q.1 q.2 = a})
    {w : Z → V → Option (WalkStep ι V) → ℝ≥0∞} (hw : ∀ y m, Measurable fun z => w z y m)
    {s : Z → RunState ι V} (hs : ∀ t, MeasurableSet {z | s z = t})
    {u : Z → ℕ → U} (hu : ∀ j, Measurable fun z => u z j) (L : List (List (WalkStep ι V))) :
    MeasurableSet {z | output smp (w z) (s z) (u z) = L} := by
  have hst : ∀ (n : ℕ) (C : Set (RunState ι V)),
      MeasurableSet {z | stateAt smp (w z) (s z) (u z) n ∈ C} := fun n C => by
    have h : {z | stateAt smp (w z) (s z) (u z) n ∈ C} =
        ⋃ t ∈ C, {z | stateAt smp (w z) (s z) (u z) n = t} := by
      ext z; simp
    rw [h]
    exact .biUnion (Set.to_countable _) fun t _ => measurableSet_stateAt smp hsmp hw hs hu n t
  have h : {z | output smp (w z) (s z) (u z) = L} =
      (⋃ n, {z | stateAt smp (w z) (s z) (u z) n ∈ {t | t.1 = 0 ∧ t.2.2.2 = L}}) ∪
        {z | L = [] ∧ ∀ n, stateAt smp (w z) (s z) (u z) n ∈ {t | t.1 ≠ 0}} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    by_cases hz : ∃ n, (stateAt smp (w z) (s z) (u z) n).1 = 0
    · obtain ⟨n, hn⟩ := hz
      constructor
      · intro hL
        exact Or.inl ⟨n, hn, (output_eq smp hn).symm.trans hL⟩
      · rintro (⟨k, hk, hL⟩ | ⟨-, h⟩)
        · rw [output_eq smp hk, hL]
        · exact absurd hn (h n)
    · have h0 : output smp (w z) (s z) (u z) = [] := by rw [output, dite_eq_right hz]
      rw [h0]
      constructor
      · intro hL
        exact Or.inr ⟨hL.symm, fun n hn => hz ⟨n, hn⟩⟩
      · rintro (⟨n, hn, -⟩ | ⟨hL, -⟩)
        · exact absurd ⟨n, hn⟩ hz
        · exact hL.symm
  rw [h]
  refine (MeasurableSet.iUnion fun n => hst n _).union ?_
  by_cases hL : L = []
  · simp only [hL, true_and, Set.ofPred_forall]
    exact .iInter fun n => hst n _
  · simp [hL]

end WalkRecord

end HDHC
