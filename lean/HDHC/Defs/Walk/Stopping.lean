module

public import HDHC.Defs.Walk.Chain

/-!
# Paths that are stopped when they leave a set

A path is cut after the first step whose endpoint is outside a set `D` of allowed positions. This
endpoint stays in the path, so the cut path shows whether the walk has left `D`: it has if and only
if the last position of the cut path is outside `D` (`WalkPath.endpoint_exitCut_notMem_iff`).
-/

@[expose] public section

namespace HDHC

namespace WalkPath

variable {ι V : Type*} (D : Set V)

open Classical in
/-- The steps of the path from `x` up to and including the first step that leaves `D`; no step if
`x` is outside `D`. -/
noncomputable def exitCut : V → List (WalkStep ι V) → List (WalkStep ι V)
  | _, [] => []
  | x, s :: l => if x ∈ D then s :: exitCut s.2 l else []

open Classical in
/-- The same for successive lifetimes: the lifetime in which the path leaves `D` is cut, and the
later ones are omitted. -/
noncomputable def exitCutTrips : V → List (List (WalkStep ι V)) → List (List (WalkStep ι V))
  | _, [] => []
  | x, l :: L => if ∀ y ∈ positions x l, y ∈ D then l :: exitCutTrips (endpoint x l) L
      else [exitCut D x l]

variable {D}

theorem exitCut_eq_self {x : V} {l : List (WalkStep ι V)} (h : ∀ y ∈ positions x l, y ∈ D) :
    exitCut D x l = l := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    have hx : x ∈ D := h x (by simp [positions])
    rw [exitCut, ite_eq_left hx, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The cut path shows whether the path has left `D`. -/
theorem endpoint_exitCut_notMem_iff {x : V} {l : List (WalkStep ι V)} :
    endpoint x (exitCut D x l) ∉ D ↔ ∃ y ∈ positions x l, y ∉ D := by
  induction l generalizing x with
  | nil => simp [exitCut, endpoint, positions]
  | cons s l ih =>
    by_cases hx : x ∈ D
    · rw [exitCut, ite_eq_left hx, endpoint, ih]
      simp [positions, hx]
    · rw [exitCut, ite_eq_right hx, endpoint]
      simp [positions, hx]

theorem exitCut_append_of_forall {x : V} {l : List (WalkStep ι V)} (l' : List (WalkStep ι V))
    (h : ∀ y ∈ positions x l, y ∈ D) :
    exitCut D x (l ++ l') = l ++ exitCut D (endpoint x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    have hx : x ∈ D := h x (by simp [positions])
    rw [List.cons_append, exitCut, ite_eq_left hx, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem exitCut_append_of_exists {x : V} {l : List (WalkStep ι V)} (l' : List (WalkStep ι V))
    (h : ∃ y ∈ positions x l, y ∉ D) : exitCut D x (l ++ l') = exitCut D x l := by
  induction l generalizing x with
  | nil =>
    have hx : x ∉ D := by simpa [positions] using h
    cases l' <;> simp [exitCut, hx]
  | cons s l ih =>
    by_cases hx : x ∈ D
    · have h' : ∃ y ∈ positions s.2 l, y ∉ D := by simpa [positions, hx] using h
      simp only [List.cons_append, exitCut, ite_eq_left hx, ih h']
    · simp [exitCut, hx]

/-- Cutting the list of lifetimes is the same as cutting the joined path. -/
theorem flatten_exitCutTrips (x : V) (L : List (List (WalkStep ι V))) :
    (exitCutTrips D x L).flatten = exitCut D x L.flatten := by
  induction L generalizing x with
  | nil => rfl
  | cons l L ih =>
    rw [exitCutTrips, List.flatten_cons]
    by_cases h : ∀ y ∈ positions x l, y ∈ D
    · rw [ite_eq_left h, List.flatten_cons, ih, exitCut_append_of_forall _ h]
    · rw [ite_eq_right h, exitCut_append_of_exists _ (by simpa using h)]
      simp

/-- Without a restriction nothing is cut. -/
@[simp] theorem exitCutTrips_univ (x : V) (L : List (List (WalkStep ι V))) :
    exitCutTrips Set.univ x L = L := by
  induction L generalizing x with
  | nil => rfl
  | cons l L ih => rw [exitCutTrips, ite_eq_left fun _ _ => Set.mem_univ _, ih]

end WalkPath

end HDHC
