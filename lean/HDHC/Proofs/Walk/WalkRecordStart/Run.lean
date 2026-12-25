module

public import HDHC.Defs.Walk.Stopping
public import HDHC.Proofs.Walk.WalkRecordStart.Uniform
public import HDHC.Proofs.Walk.WalkRecordStart.Reading

/-!
# The walk driven by one uniform variable

Helpers for `WalkRecordStart.Stmt`. `runD W D M y u X` makes at most `M` steps from `y`, none from a
position outside `D`; each step is chosen by the uniform variable `u`, which is then rescaled and
used again. `queryList` lists the indices read on the way. For `D = univ` one gets the walk itself.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HDHC.WalkRecordStart

variable {ι V I : Type*} {S : I → Type*} [Countable ι] [Countable V]

section Run

variable (W : (∀ i, S i) → KilledWalk ι V) (nbhd : V → Finset I) (D : Set V)

open Classical in
/-- At most `M` steps from `y`; no step is made from a position outside `D`. -/
noncomputable def runD : ℕ → V → ℝ → (∀ i, S i) → Option (List (WalkStep ι V))
  | 0, _, _, _ => some []
  | M + 1, y, u, X =>
    if y ∈ D then (sel ((W X).stepWeight y) u).bind fun s =>
      (runD M s.2 (rsc ((W X).stepWeight y) s u) X).map (s :: ·)
    else some []

open Classical in
/-- The indices read during these steps; nothing is read at a position outside `D`. -/
noncomputable def queryList : ℕ → V → ℝ → (∀ i, S i) → List I
  | 0, y, _, _ => if y ∈ D then (nbhd y).toList else []
  | M + 1, y, u, X =>
    if y ∈ D then (nbhd y).toList ++ (sel ((W X).stepWeight y) u).elim [] fun s =>
      queryList M s.2 (rsc ((W X).stepWeight y) s u) X
    else []

variable {W nbhd D}

theorem runD_of_run (M : ℕ) (y : V) (u : ℝ) (X : ∀ i, S i) {l : List (WalkStep ι V)}
    (h : runD W univ M y u X = some l) : runD W D M y u X = some (WalkPath.exitCut D y l) := by
  induction M generalizing y u l with
  | zero =>
    obtain rfl : [] = l := by simpa [runD] using h
    rfl
  | succ M ih =>
    simp only [runD, mem_univ, ite_true] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.1 h
    rw [runD, WalkPath.exitCut]
    split_ifs
    · rw [hs, Option.bind_some, ih _ _ h']; rfl
    · rfl

theorem length_of_run (M : ℕ) (y : V) (u : ℝ) (X : ∀ i, S i) {l : List (WalkStep ι V)}
    (h : runD W univ M y u X = some l) : l.length = M := by
  induction M generalizing y u l with
  | zero =>
    obtain rfl : [] = l := by simpa [runD] using h
    rfl
  | succ M ih =>
    simp only [runD, mem_univ, ite_true] at h
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.1 h
    simp [ih _ _ h']

/-- The product of the transition probabilities along a path. -/
noncomputable def stepsWeight (w : KilledWalk ι V) : V → List (WalkStep ι V) → ℝ≥0∞
  | _, [] => 1
  | x, s :: l => w.stepWeight x s * stepsWeight w s.2 l

theorem unif_run {X : ∀ i, S i}
    (h1 : ∀ y, ∑' s, (W X).stepWeight y s = 1) (y : V) (l : List (WalkStep ι V)) :
    unif {u | runD W univ l.length y u X = some l} = stepsWeight (W X) y l := by
  induction l generalizing y with
  | nil => simp [runD, stepsWeight]
  | cons s l ih =>
    rw [stepsWeight, ← ih s.2, ← unif_sel (h1 y).le]
    congr 1
    ext u
    simp only [mem_ofPred_eq, List.length_cons, runD, mem_univ, ite_true, Option.bind_eq_some_iff,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨s', h, l', h', e⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨s, h, l, h', rfl⟩

theorem readOn_queryList
    (hl : ∀ y X X', (∀ i ∈ nbhd y, X i = X' i) → (W X).stepWeight y = (W X').stepWeight y)
    (M : ℕ) (y : V) (u : ℝ) (l₀ : List I) : ReadOn l₀ (queryList W nbhd D M y u) := by
  induction M generalizing y u l₀ with
  | zero => exact ReadOn.const _ _
  | succ M ih =>
    by_cases hy : y ∈ D
    swap
    · have : queryList W nbhd D (M + 1) y u = fun _ => [] := by funext X; simp [queryList, hy]
      rw [this]; exact ReadOn.const _ _
    have e : queryList W nbhd D (M + 1) y u = fun X => (nbhd y).toList ++
        (sel ((W X).stepWeight y) u).elim [] fun s =>
          queryList W nbhd D M s.2 (rsc ((W X).stepWeight y) s u) X := by
      funext X; simp [queryList, hy]
    rw [e]
    refine ReadOn.append (g := fun X => (sel ((W X).stepWeight y) u).elim [] fun s =>
      queryList W nbhd D M s.2 (rsc ((W X).stepWeight y) s u) X) ?_
    have hw : ∀ X X' : ∀ i, S i, (∀ i ∈ l₀ ++ (nbhd y).toList, X i = X' i) →
        (W X).stepWeight y = (W X').stepWeight y := fun X X' h =>
      hl y X X' fun i hi => h i (List.mem_append_right _ (Finset.mem_toList.2 hi))
    refine ReadOn.branch (c := fun X => sel ((W X).stepWeight y) u)
      (g := fun X₀ a X => a.elim [] fun s =>
        queryList W nbhd D M s.2 (rsc ((W X₀).stepWeight y) s u) X)
      (fun X X' h => by rw [hw X X' h]) (fun X X' a h => by rw [hw X X' h])
      fun X₀ a => ?_
    cases a with
    | none => exact ReadOn.const _ _
    | some s => exact ih _ _ _

/-- The stopped walk depends on the array only through the indices it reads. -/
theorem runD_congr
    (hl : ∀ y X X', (∀ i ∈ nbhd y, X i = X' i) → (W X).stepWeight y = (W X').stepWeight y)
    (M : ℕ) (y : V) (u : ℝ) (X X' : ∀ i, S i)
    (h : ∀ i ∈ queryList W nbhd D M y u X, X i = X' i) :
    runD W D M y u X' = runD W D M y u X := by
  induction M generalizing y u with
  | zero => rfl
  | succ M ih =>
    by_cases hy : y ∈ D
    swap
    · simp [runD, hy]
    simp only [queryList, hy, ite_true] at h
    have hw := hl y X X' fun i hi => h i (List.mem_append_left _ (Finset.mem_toList.2 hi))
    simp only [runD, hy, ite_true, ← hw]
    cases hs : sel ((W X).stepWeight y) u with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      rw [ih]
      intro i hi
      refine h i (List.mem_append_right _ ?_)
      rw [hs]; exact hi

theorem mem_queryList (M : ℕ) (y : V) (u : ℝ) (X : ∀ i, S i) {l : List (WalkStep ι V)}
    (h : runD W D M y u X = some l) (i : I) :
    i ∈ queryList W nbhd D M y u X ↔ ∃ y' ∈ WalkPath.positions y l, y' ∈ D ∧ i ∈ nbhd y' := by
  induction M generalizing y u l with
  | zero =>
    obtain rfl : [] = l := by simpa [runD] using h
    by_cases hy : y ∈ D <;> simp [queryList, WalkPath.positions, hy]
  | succ M ih =>
    by_cases hy : y ∈ D
    swap
    · obtain rfl : [] = l := by simpa [runD, hy] using h
      simp [queryList, WalkPath.positions, hy]
    simp only [runD, hy, ite_true] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [queryList, hy, ite_true, hs, List.mem_append, Option.elim_some, ih _ _ h',
      Finset.mem_toList]
    simp [WalkPath.positions, hy]

end Run

/-! ## Measurability -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A function that branches on a countable choice is measurable if every branch is. -/
theorem measurableSet_branch {A Y : Type*} [Countable A] {c : Ω → Option A}
    (hc : ∀ a, MeasurableSet {ω | c ω = some a}) {g : Ω → Option A → Y} (y : Y)
    (hg : ∀ a, MeasurableSet {ω | g ω a = y}) : MeasurableSet {ω | g ω (c ω) = y} := by
  have hn : MeasurableSet {ω | c ω = none} := by
    have : {ω | c ω = none} = (⋃ a, {ω | c ω = some a})ᶜ := by
      ext ω; simp [Option.eq_none_iff_forall_ne_some]
    rw [this]; exact (MeasurableSet.iUnion hc).compl
  have : {ω | g ω (c ω) = y} = ⋃ a, {ω | c ω = a} ∩ {ω | g ω a = y} := by
    ext ω; simp
  rw [this]
  refine MeasurableSet.iUnion fun a => MeasurableSet.inter ?_ (hg a)
  cases a
  exacts [hn, hc _]

/-- A function of a value in a countable set. -/
theorem measurableSet_comp_countable {A B : Type*} [Countable A] {g : A → B} {f : Ω → A} (b : B)
    (hf : ∀ a, MeasurableSet {ω | f ω = a}) : MeasurableSet {ω | g (f ω) = b} := by
  have : {ω | g (f ω) = b} = ⋃ a : {a // g a = b}, {ω | f ω = a} := by ext ω; simp
  rw [this]; exact MeasurableSet.iUnion fun a => hf a

variable {W : (∀ i, S i) → KilledWalk ι V} {nbhd : V → Finset I}
  {D : Set V} [∀ i, MeasurableSpace (S i)] {F : Ω → ∀ i, S i} {f : Ω → ℝ}

theorem measurableSet_runD (hw : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hF : Measurable F) (M : ℕ) (y : V) (hf : Measurable f)
    (o : Option (List (WalkStep ι V))) :
    MeasurableSet {ω | runD W D M y (f ω) (F ω) = o} := by
  induction M generalizing y f o with
  | zero => exact MeasurableSet.const (some [] = o)
  | succ M ih =>
    by_cases hy : y ∈ D
    swap
    · simp only [runD, hy, ite_false]; exact MeasurableSet.const (some [] = o)
    simp only [runD, hy, ite_true]
    have hp : ∀ s, Measurable fun ω => (W (F ω)).stepWeight y s := fun s => (hw y s).comp hF
    refine measurableSet_branch (c := fun ω => sel ((W (F ω)).stepWeight y) (f ω))
      (measurableSet_sel hp hf) (g := fun ω a => a.bind fun s =>
        (runD W D M s.2 (rsc ((W (F ω)).stepWeight y) s (f ω)) (F ω)).map (s :: ·)) o fun a => ?_
    cases a with
    | none => exact MeasurableSet.const (none = o)
    | some s =>
      exact measurableSet_comp_countable (g := Option.map (s :: ·)) o
        fun o' => ih _ (measurable_rsc hp hf s) _

theorem measurableSet_queryList (hw : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hF : Measurable F) (M : ℕ) (y : V) (hf : Measurable f) [Countable I] (l : List I) :
    MeasurableSet {ω | queryList W nbhd D M y (f ω) (F ω) = l} := by
  induction M generalizing y f l with
  | zero => exact MeasurableSet.const (_ = l)
  | succ M ih =>
    by_cases hy : y ∈ D
    swap
    · simp only [queryList, hy, ite_false]; exact MeasurableSet.const ([] = l)
    simp only [queryList, hy, ite_true]
    have hp : ∀ s, Measurable fun ω => (W (F ω)).stepWeight y s := fun s => (hw y s).comp hF
    refine measurableSet_branch (c := fun ω => sel ((W (F ω)).stepWeight y) (f ω))
      (measurableSet_sel hp hf) (g := fun ω a => (nbhd y).toList ++ a.elim [] fun s =>
        queryList W nbhd D M s.2 (rsc ((W (F ω)).stepWeight y) s (f ω)) (F ω)) l fun a => ?_
    cases a with
    | none => exact MeasurableSet.const ((nbhd y).toList ++ [] = l)
    | some s =>
      exact measurableSet_comp_countable (g := ((nbhd y).toList ++ ·)) l
        fun l' => ih _ (measurable_rsc hp hf s) _

end Meas

/-! ## The transition probabilities -/

omit [Countable ι] [Countable V] in
theorem stepWeight_congr_of_nbhd {W : (∀ i, S i) → KilledWalk ι V} {κ t : ℝ} {nbhd : V → Finset I}
    (hc : ∀ X, (W X).clock = κ ∧ (W X).time = t)
    (hl : ∀ (x : V) (X X' : ∀ i, S i), (∀ i ∈ nbhd x, X i = X' i) →
      (W X).mass x = (W X').mass x ∧ ∀ c y, (W X).net.rate c x y = (W X').net.rate c x y)
    (y : V) (X X' : ∀ i, S i) (h : ∀ i ∈ nbhd y, X i = X' i) :
    (W X).stepWeight y = (W X').stepWeight y := by
  classical
  obtain ⟨h1, h2⟩ := hl y X X' h
  funext ⟨c, y'⟩
  cases c <;>
    simp only [KilledWalk.stepWeight, RateNetwork.totalRate, h1, h2, (hc X).1, (hc X').1]

theorem measurable_stepWeight [∀ i, MeasurableSpace (S i)]
    {W : (∀ i, S i) → KilledWalk ι V} {κ t : ℝ} (hc : ∀ X, (W X).clock = κ ∧ (W X).time = t)
    (hr : ∀ c x y, Measurable fun X => (W X).net.rate c x y)
    (hm : ∀ x, Measurable fun X => (W X).mass x) (y : V) (s : WalkStep ι V) :
    Measurable fun X => (W X).stepWeight y s := by
  classical
  have hd : Measurable fun X => ENNReal.ofReal ((W X).clock * (W X).mass y) := by
    simp only [(hc _).1]; exact ((hm y).const_mul κ).ennreal_ofReal
  obtain ⟨c, y'⟩ := s
  cases c with
  | some c => exact (hr c y y').coe_nnreal_ennreal.div hd
  | none =>
    simp only [KilledWalk.stepWeight, RateNetwork.totalRate]
    split_ifs
    · exact measurable_const.sub ((Measurable.tsum fun e : ι × V =>
        (hr e.1 y e.2).coe_nnreal_ennreal).div hd)
    · exact measurable_const

end HDHC.WalkRecordStart
