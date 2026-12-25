module

public import HDHC.Proofs.Walk.WalkRecordStart.Lifetimes

/-!
# The output of the walk with a random start

Helpers for `WalkRecordStart.Stmt`. One uniform variable `u` chooses the index `z` and the lengths
of the lifetimes with the probabilities `p`, then the start `x` with the probabilities `σ z X`, then
the steps. `fullOutput` is the start with the lifetimes of the walk, `stoppedOutput` the same for
the walk stopped at the first position outside `D z`, and `readList` lists the indices that the
stopped walk reads.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HDHC.WalkRecordStart

variable {ι V I Z : Type*} {S : I → Type*} [Countable ι] [Countable V] [Countable Z]
  (W : (∀ i, S i) → KilledWalk ι V) (nbhd : V → Finset I) (p : Z × List ℕ → ℝ≥0∞)
  (init : Z → Finset I) (σ : Z → (∀ i, S i) → V → ℝ≥0∞) (D : Z → Set V)

/-- What is left of the variable after the choice of `a = (z, lengths)` and of the start `x`. -/
noncomputable def walkVariable (a : Z × List ℕ) (x : V) (u : ℝ) (X : ∀ i, S i) : ℝ :=
  rsc (σ a.1 X) x (rsc p a u)

/-- The indices read: first `init z`, then those near the positions of the stopped walk. -/
noncomputable def readList (u : ℝ) (X : ∀ i, S i) : List I :=
  (sel p u).elim [] fun a => (init a.1).toList ++
    (sel (σ a.1 X) (rsc p a u)).elim [] fun x =>
      queryList W nbhd (D a.1) a.2.sum x (walkVariable p σ a x u X) X

/-- The index, the start and the lifetimes of the walk. -/
noncomputable def fullOutput (u : ℝ) (X : ∀ i, S i) :
    Option ((Z × V) × List (List (WalkStep ι V))) :=
  (sel p u).bind fun a => (sel (σ a.1 X) (rsc p a u)).bind fun x =>
    (runD W univ a.2.sum x (walkVariable p σ a x u X) X).map fun l => ((a.1, x), cutAt a.2 l)

/-- The index, the start and the lifetimes of the stopped walk. -/
noncomputable def stoppedOutput (u : ℝ) (X : ∀ i, S i) :
    Option ((Z × V) × List (List (WalkStep ι V))) :=
  (sel p u).bind fun a => (sel (σ a.1 X) (rsc p a u)).bind fun x =>
    (runD W (D a.1) a.2.sum x (walkVariable p σ a x u X) X).map fun l =>
      ((a.1, x), WalkPath.exitCutTrips (D a.1) x (cutAt a.2 l))

variable {W nbhd p init σ D}

theorem stoppedOutput_of_fullOutput (u : ℝ) (X : ∀ i, S i) (z : Z) (x : V)
    (L : List (List (WalkStep ι V))) (h : fullOutput W p σ u X = some ((z, x), L)) :
    stoppedOutput W p σ D u X = some ((z, x), WalkPath.exitCutTrips (D z) x L) := by
  simp only [fullOutput, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨z', Ns⟩, h1, x', h2, l, h3, e⟩ := h
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  simp only [stoppedOutput, h1, h2, Option.bind_some, runD_of_run _ _ _ _ h3, Option.map_some,
    exitCutTrips_cutAt _ _ _ (length_of_run _ _ _ _ h3)]

theorem readOn_readList
    (hl : ∀ y X X', (∀ i ∈ nbhd y, X i = X' i) → (W X).stepWeight y = (W X').stepWeight y)
    (hσl : ∀ z X X', (∀ i ∈ init z, X i = X' i) → σ z X = σ z X') (u : ℝ) :
    ReadOn [] (readList W nbhd p init σ D u) := by
  change ReadOn [] fun X => (sel p u).elim [] fun a => _
  cases sel p u with
  | none => exact ReadOn.const _ _
  | some a =>
    refine ReadOn.append (g := fun X => (sel (σ a.1 X) (rsc p a u)).elim [] fun x =>
      queryList W nbhd (D a.1) a.2.sum x (walkVariable p σ a x u X) X) ?_
    have hw : ∀ X X' : ∀ i, S i, (∀ i ∈ [] ++ (init a.1).toList, X i = X' i) →
        σ a.1 X = σ a.1 X' := fun X X' h =>
      hσl a.1 X X' fun i hi => h i (List.mem_append_right _ (Finset.mem_toList.2 hi))
    refine ReadOn.branch (c := fun X => sel (σ a.1 X) (rsc p a u))
      (g := fun X₀ b X => b.elim [] fun x =>
        queryList W nbhd (D a.1) a.2.sum x (walkVariable p σ a x u X₀) X)
      (fun X X' h => by rw [hw X X' h])
      (fun X X' b h => by simp only [walkVariable]; rw [hw X X' h]) fun X₀ b => ?_
    cases b with
    | none => exact ReadOn.const _ _
    | some x => exact readOn_queryList hl _ _ _ _

/-- The stopped output depends on the array only through the indices read. -/
theorem stoppedOutput_congr
    (hl : ∀ y X X', (∀ i ∈ nbhd y, X i = X' i) → (W X).stepWeight y = (W X').stepWeight y)
    (hσl : ∀ z X X', (∀ i ∈ init z, X i = X' i) → σ z X = σ z X') (u : ℝ) (X X' : ∀ i, S i)
    (h : ∀ i ∈ readList W nbhd p init σ D u X, X i = X' i) :
    stoppedOutput W p σ D u X' = stoppedOutput W p σ D u X := by
  simp only [readList] at h
  simp only [stoppedOutput]
  cases h1 : sel p u with
  | none => rfl
  | some a =>
    rw [h1] at h
    simp only [Option.elim_some, List.mem_append, Finset.mem_toList] at h
    have hw := hσl a.1 X X' fun i hi => h i (Or.inl hi)
    simp only [Option.bind_some, walkVariable, ← hw]
    cases h2 : sel (σ a.1 X) (rsc p a u) with
    | none => rfl
    | some x =>
      rw [h2] at h
      simp only [Option.bind_some]
      exact congrArg _ (runD_congr hl _ _ _ X X' fun i hi => h i (Or.inr hi))

/-! ## Measurability in the variable and the array -/

variable [∀ i, MeasurableSpace (S i)]

theorem measurable_choiceVariable (a : Z × List ℕ) : Measurable (rsc p a) :=
  measurable_rsc (p := fun _ : ℝ => p) (fun _ => measurable_const) measurable_id a

theorem measurableSet_choice (a : Z × List ℕ) : MeasurableSet {u | sel p u = some a} :=
  measurableSet_sel (p := fun _ : ℝ => p) (fun _ => measurable_const) measurable_id a

theorem measurableSet_start (hσ : ∀ z x, Measurable fun X => σ z X x) (a : Z × List ℕ) (x : V) :
    MeasurableSet {q : ℝ × ∀ i, S i | sel (σ a.1 q.2) (rsc p a q.1) = some x} :=
  measurableSet_sel (p := fun q : ℝ × ∀ i, S i => σ a.1 q.2)
    (fun x => (hσ a.1 x).comp measurable_snd) ((measurable_choiceVariable a).comp measurable_fst) x

theorem measurable_walkVariable (hσ : ∀ z x, Measurable fun X => σ z X x) (a : Z × List ℕ)
    (x : V) : Measurable fun q : ℝ × ∀ i, S i => walkVariable p σ a x q.1 q.2 :=
  measurable_rsc (p := fun q : ℝ × ∀ i, S i => σ a.1 q.2)
    (fun x => (hσ a.1 x).comp measurable_snd) ((measurable_choiceVariable a).comp measurable_fst) x

theorem measurableSet_readList [Countable I]
    (hsm : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hσ : ∀ z x, Measurable fun X => σ z X x) (l : List I) :
    MeasurableSet {q : ℝ × ∀ i, S i | readList W nbhd p init σ D q.1 q.2 = l} := by
  refine measurableSet_branch (c := fun q : ℝ × ∀ i, S i => sel p q.1)
    (fun a => measurable_fst (measurableSet_choice a))
    (g := fun q o => o.elim [] fun a => (init a.1).toList ++
      (sel (σ a.1 q.2) (rsc p a q.1)).elim [] fun x =>
        queryList W nbhd (D a.1) a.2.sum x (walkVariable p σ a x q.1 q.2) q.2) l fun o => ?_
  cases o with
  | none => exact MeasurableSet.const ([] = l)
  | some a =>
    refine measurableSet_branch (c := fun q : ℝ × ∀ i, S i => sel (σ a.1 q.2) (rsc p a q.1))
      (measurableSet_start hσ a) (g := fun q o => (init a.1).toList ++ o.elim [] fun x =>
        queryList W nbhd (D a.1) a.2.sum x (walkVariable p σ a x q.1 q.2) q.2) l fun o => ?_
    cases o with
    | none => exact MeasurableSet.const ((init a.1).toList ++ [] = l)
    | some x =>
      exact measurableSet_comp_countable (g := ((init a.1).toList ++ ·)) l
        fun l' => measurableSet_queryList hsm measurable_snd _ _ (measurable_walkVariable hσ a x) l'

/-- Both outputs have this form. -/
theorem measurableSet_output {Y : Type*}
    (hsm : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hσ : ∀ z x, Measurable fun X => σ z X x) (E : Z → Set V)
    (g : Z × List ℕ → V → List (WalkStep ι V) → Y) (o : Option Y) :
    MeasurableSet {q : ℝ × ∀ i, S i | ((sel p q.1).bind fun a =>
      (sel (σ a.1 q.2) (rsc p a q.1)).bind fun x =>
        (runD W (E a.1) a.2.sum x (walkVariable p σ a x q.1 q.2) q.2).map (g a x)) = o} := by
  refine measurableSet_branch (c := fun q : ℝ × ∀ i, S i => sel p q.1)
    (fun a => measurable_fst (measurableSet_choice a))
    (g := fun q c => c.bind fun a => (sel (σ a.1 q.2) (rsc p a q.1)).bind fun x =>
      (runD W (E a.1) a.2.sum x (walkVariable p σ a x q.1 q.2) q.2).map (g a x)) o fun c => ?_
  cases c with
  | none => exact MeasurableSet.const (none = o)
  | some a =>
    refine measurableSet_branch (c := fun q : ℝ × ∀ i, S i => sel (σ a.1 q.2) (rsc p a q.1))
      (measurableSet_start hσ a) (g := fun q c => c.bind fun x =>
        (runD W (E a.1) a.2.sum x (walkVariable p σ a x q.1 q.2) q.2).map (g a x)) o fun c => ?_
    cases c with
    | none => exact MeasurableSet.const (none = o)
    | some x =>
      exact measurableSet_comp_countable (g := Option.map (g a x)) o
        fun l => measurableSet_runD hsm measurable_snd _ _ (measurable_walkVariable hσ a x) l

end HDHC.WalkRecordStart
