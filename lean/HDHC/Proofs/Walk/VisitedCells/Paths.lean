module

public import HDHC.Defs.Walk.SanityChain

/-!
# Splitting killed paths

Helpers for `VisitedCells.Stmt`.

* The cells visited by a joined path.
* The first passage decomposition: splitting a path at its shortest prefix with a property takes the
  place of the strong Markov property.
* The first of `q + 1` lifetimes.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC.W3

variable {ι V I : Type*}

open KilledWalk WalkPath

theorem endpoint_append (x : V) (l l' : List (WalkStep ι V)) :
    endpoint x (l ++ l') = endpoint (endpoint x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => exact ih s.2

theorem endpoint_mem_positions (x : V) (l : List (WalkStep ι V)) :
    endpoint x l ∈ positions x l := by
  induction l generalizing x with
  | nil => simp [positions, endpoint]
  | cons s l ih => exact List.mem_cons_of_mem _ (ih s.2)

theorem mem_positions_append (x y : V) (l l' : List (WalkStep ι V)) :
    y ∈ positions x (l ++ l') ↔ y ∈ positions x l ∨ y ∈ positions (endpoint x l) l' := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append, positions, List.map_nil, endpoint, List.mem_cons]
    tauto
  | cons s l ih =>
    have h1 : positions x (s :: l ++ l') = x :: positions s.2 (l ++ l') := rfl
    have h2 : positions x (s :: l) = x :: positions s.2 l := rfl
    rw [h1, h2, List.mem_cons, List.mem_cons, ih, or_assoc]
    rfl

theorem visited_append (cell : V → I) (x : V) (l l' : List (WalkStep ι V)) :
    visited cell x (l ++ l') = visited cell x l ∪ visited cell (endpoint x l) l' := by
  ext z
  simp only [visited, Set.mem_ofPred_eq, Set.mem_union, mem_positions_append]
  constructor
  · rintro ⟨y, h | h, rfl⟩
    exacts [Or.inl ⟨y, h, rfl⟩, Or.inr ⟨y, h, rfl⟩]
  · rintro (⟨y, h, rfl⟩ | ⟨y, h, rfl⟩)
    exacts [⟨y, Or.inl h, rfl⟩, ⟨y, Or.inr h, rfl⟩]

theorem finite_visited (cell : V → I) (x : V) (l : List (WalkStep ι V)) :
    (visited cell x l).Finite := by
  refine ((positions x l).finite_toSet.image cell).subset ?_
  rintro z ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

theorem ncard_visited_append_le (cell : V → I) (x : V) (l l' : List (WalkStep ι V)) :
    (visited cell x (l ++ l')).ncard ≤
      (visited cell x l).ncard + (visited cell (endpoint x l) l').ncard := by
  rw [visited_append]
  exact Set.ncard_union_le _ _

/-- One more step adds at most one cell. -/
theorem ncard_visited_concat_le (cell : V → I) (x : V) (l : List (WalkStep ι V))
    (s : WalkStep ι V) :
    (visited cell x (l ++ [s])).ncard ≤ (visited cell x l).ncard + 1 := by
  have h : visited cell x (l ++ [s]) ⊆ insert (cell s.2) (visited cell x l) := by
    rw [visited_append]
    rintro z (h | ⟨y, hy, rfl⟩)
    · exact Set.mem_insert_of_mem _ h
    · have h2 : positions (endpoint x l) [s] = [endpoint x l, s.2] := rfl
      rw [h2, List.mem_cons, List.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Set.mem_insert_of_mem _ ⟨_, endpoint_mem_positions x l, rfl⟩
      · exact Set.mem_insert _ _
  exact (Set.ncard_le_ncard h ((finite_visited cell x l).insert _)).trans (Set.ncard_insert_le _ _)

/-! ## First passage -/

/-- The weight of the first steps of a path, without the factor of the end. -/
noncomputable def stepsWeight (W : KilledWalk ι V) : V → List (WalkStep ι V) → ℝ≥0∞
  | _, [] => 1
  | x, s :: l => ENNReal.ofReal W.theta * W.stepWeight x s * stepsWeight W s.2 l

theorem pathWeight_append (W : KilledWalk ι V) (x : V) (l l' : List (WalkStep ι V)) :
    W.pathWeight x (l ++ l') = stepsWeight W x l * W.pathWeight (endpoint x l) l' := by
  induction l generalizing x with
  | nil => simp [stepsWeight, endpoint]
  | cons s l ih =>
    rw [List.cons_append, pathWeight, ih, stepsWeight, endpoint]
    ring

/-- The paths that have the property `P` only at their end. -/
def firstPassage (P : List (WalkStep ι V) → Prop) : Set (List (WalkStep ι V)) :=
  {l | P l ∧ ∀ n < l.length, ¬ P (l.take n)}

/-- A path with the property `P` is split at its first passage, once. -/
theorem tsum_firstPassage (W : KilledWalk ι V) (x : V) (P : List (WalkStep ι V) → Prop)
    (F : List (WalkStep ι V) → ℝ≥0∞)
    (hF : ∀ l, ¬ P l → F l = 0) :
    ∑' l, W.pathWeight x l * F l =
      ∑' l₁ : firstPassage P, stepsWeight W x l₁ *
        ∑' l₂, W.pathWeight (endpoint x l₁.1) l₂ * F (l₁.1 ++ l₂) := by
  set g : firstPassage P × List (WalkStep ι V) → List (WalkStep ι V) := fun p => p.1.1 ++ p.2
  have hlen : ∀ (p p' : firstPassage P × List (WalkStep ι V)), g p = g p' →
      ¬ p.1.1.length < p'.1.1.length := by
    intro p p' h hlt
    refine p'.1.2.2 _ hlt ?_
    have h1 : p'.1.1.take p.1.1.length = p.1.1 := by
      have h2 := congrArg (List.take p.1.1.length) h
      simp only [g] at h2
      rw [List.take_left, List.take_append_of_le_length hlt.le] at h2
      exact h2.symm
    rw [h1]
    exact p.1.2.1
  have hg : Function.Injective g := by
    intro p p' h
    have h1 : p.1.1.length = p'.1.1.length :=
      le_antisymm (not_lt.1 (hlen p' p h.symm)) (not_lt.1 (hlen p p' h))
    obtain ⟨h2, h3⟩ := List.append_inj h h1
    exact Prod.ext (Subtype.ext h2) h3
  have hsupp : Function.support (fun l => W.pathWeight x l * F l) ⊆ Set.range g := by
    intro l hl
    have hPl : P l := by
      by_contra h
      exact hl (by simp [hF l h])
    classical
    have hex : ∃ n, P (l.take n) := ⟨l.length, by rwa [List.take_length]⟩
    have hle : Nat.find hex ≤ l.length := Nat.find_min' hex (by rwa [List.take_length])
    have hfp : l.take (Nat.find hex) ∈ firstPassage P := by
      refine ⟨Nat.find_spec hex, fun n hn => ?_⟩
      rw [List.length_take, min_eq_left hle] at hn
      rw [List.take_take, min_eq_left hn.le]
      exact Nat.find_min hex hn
    exact ⟨(⟨_, hfp⟩, l.drop (Nat.find hex)), List.take_append_drop _ _⟩
  rw [← hg.tsum_eq hsupp, ENNReal.tsum_prod']
  refine tsum_congr fun l₁ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun l₂ => by rw [pathWeight_append, mul_assoc]

/-! ## Successive lifetimes -/

theorem lexpectLifetimes_zero (W : KilledWalk ι V) (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes 0 x Φ = Φ [] := by
  rw [lexpectLifetimes, tsum_eq_single []]
  · simp [lifetimesWeight]
  · intro L hL
    cases L with
    | nil => exact absurd rfl hL
    | cons l L => simp [lifetimesWeight]

/-- The first of `q + 1` lifetimes. -/
theorem lexpectLifetimes_succ (W : KilledWalk ι V) (q : ℕ) (x : V)
    (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes (q + 1) x Φ =
      ∑' l, W.pathWeight x l * W.lexpectLifetimes q (endpoint x l) fun l' => Φ (l ++ l') := by
  rw [lexpectLifetimes, tsum_list]
  simp only [lifetimesWeight, zero_mul, zero_add]
  refine tsum_congr fun l => ?_
  rw [lexpectLifetimes, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun L => by rw [List.flatten_cons, mul_assoc]

theorem lexpectLifetimes_one (W : KilledWalk ι V) (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes 1 x Φ = W.lexpect x Φ := by
  rw [lexpectLifetimes_succ]
  simp only [lexpectLifetimes_zero, List.append_nil]
  rfl

end HDHC.W3
