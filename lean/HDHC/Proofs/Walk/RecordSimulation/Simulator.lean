module

public import HDHC.Proofs.Walk.RecordLocality.Fill
public import HDHC.Proofs.Walk.RecordSimulation.Values

/-!
# The procedure that simulates on the blocks

Helper for `RecordSimulation.Stmt`. The simulated run follows a sequence `z` if the procedure, fed
with the drawn values, queries `z` (`Follows`). The simulator reads one block after the other:
always the first unread block near the indices of the shortest followed sequence that needs one
(`Wants`). It reads each block at most once, and it stops when it has all blocks near the queries of
the simulated run.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.SimW1

open RecordW1

variable {Ξ I J : Type*} [MeasurableSpace Ξ] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  [∀ i, StandardBorelSpace (S i)] [Countable I] [Countable J] {near : I → I → Prop}
  {B : J → Set I} {Q : Measure (∀ i, S i)} [IsProbabilityMeasure Q] {P : Procedure Ξ S}

/-- The seed of the simulator: the old seed and the uniform variables. -/
abbrev Seed (Ξ : Type*) := Ξ × (ℕ → unitInterval)

/-- The data of a block. -/
abbrev Block (S : I → Type*) (B : J → Set I) (j : J) := ∀ a : B j, S a

variable (near B Q P)

/-- The simulated run queries `z` in its first `n` steps. -/
def Follows {n : ℕ} (z : Fin n → I) (ξ : Seed Ξ) (y : ∀ j, Block S B j) : Prop :=
  QuerySeq P n z ξ.1 (simVal near B Q n z (ξ.2, y))

/-- The simulated run queries exactly `z`. -/
def Finishes {n : ℕ} (z : Fin n → I) (ξ : Seed Ξ) (y : ∀ j, Block S B j) : Prop :=
  EndsSeq P z ξ.1 (simVal near B Q n z (ξ.2, y))

variable {near B Q P}

omit [Countable I] [Countable J] in
theorem measurableSet_follows {n : ℕ} (z : Fin n → I) :
    MeasurableSet {q : Seed Ξ × ∀ j, Block S B j | Follows near B Q P z q.1 q.2} := by
  have h : Measurable fun q : Seed Ξ × ∀ j, Block S B j =>
      (q.1.1, simVal near B Q n z (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_simVal near B Q n z).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h (measurableSet_querySeq P n z)

omit [Countable J] in
theorem measurableSet_finishes {n : ℕ} (z : Fin n → I) :
    MeasurableSet {q : Seed Ξ × ∀ j, Block S B j | Finishes near B Q P z q.1 q.2} := by
  have h : Measurable fun q : Seed Ξ × ∀ j, Block S B j =>
      (q.1.1, simVal near B Q n z (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_simVal near B Q n z).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h (measurableSet_endsSeq P z)

omit [Countable I] [Countable J] in
theorem follows_congr {n : ℕ} {z : Fin (n + 1) → I} {ξ : Seed Ξ} {y y' : ∀ j, Block S B j}
    (h : ∀ j ∈ nearBlocks near B (Set.range (Fin.init z)), y j = y' j) :
    Follows near B Q P z ξ y ↔ Follows near B Q P z ξ y' := by
  have key : simVal near B Q n (Fin.init z) (ξ.2, y) =
      simVal near B Q n (Fin.init z) (ξ.2, y') :=
    simVal_congr near B Q n _ _ _ (fun _ _ => rfl) h
  unfold Follows
  rw [QuerySeq, QuerySeq, simVal_castSucc, simVal_castSucc, key]

omit [Countable I] [Countable J] in
/-- A shorter beginning of a followed sequence is followed. -/
theorem follows_of_le {ξ : Seed Ξ} {y : ∀ j, Block S B j} {n m : ℕ} (hnm : n ≤ m)
    {z : Fin m → I} (h : Follows near B Q P z ξ y) :
    Follows near B Q P (fun k : Fin n => z (k.castLE hnm)) ξ y := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih =>
    refine ih (z := Fin.init z) ?_
    have := h.1
    rwa [simVal_castSucc] at this

omit [Countable I] [Countable J] in
/-- The simulated run is determined by the seed and the blocks. -/
theorem follows_unique {ξ : Seed Ξ} {y : ∀ j, Block S B j} : ∀ {n : ℕ} {z z' : Fin n → I},
    Follows near B Q P z ξ y → Follows near B Q P z' ξ y → z = z'
  | 0, _, _, _, _ => funext fun k => k.elim0
  | n + 1, z, z', h, h' => by
    have hi : Fin.init z = Fin.init z' := by
      refine follows_unique (ξ := ξ) (y := y) (z := Fin.init z) (z' := Fin.init z') ?_ ?_
      · exact follows_of_le (Nat.le_succ n) h
      · exact follows_of_le (Nat.le_succ n) h'
    have key : ∀ w : Fin (n + 1) → I, Follows near B Q P w ξ y →
        P.query n ξ.1 (readSeq (Fin.init w) (simVal near B Q n (Fin.init w) (ξ.2, y))) =
          some (w (Fin.last n)) := fun w hw => by
      have := hw.2
      rwa [simVal_castSucc] at this
    have hl : z (Fin.last n) = z' (Fin.last n) := by
      have h1 := key z h
      have h2 := key z' h'
      rw [hi] at h1
      exact Option.some.inj (h1.symm.trans h2)
    rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self z', hi, hl]

omit [Countable I] [Countable J] in
/-- No followed sequence is longer than a finished one. -/
theorem le_of_finishes {ξ : Seed Ξ} {y : ∀ j, Block S B j} {n m : ℕ} {z : Fin n → I}
    {z' : Fin m → I} (h : Finishes near B Q P z ξ y) (h' : Follows near B Q P z' ξ y) :
    m ≤ n := by
  by_contra hlt
  have h1 := follows_of_le (show n + 1 ≤ m by omega) h'
  set w : Fin (n + 1) → I := fun k => z' (k.castLE (by omega)) with hw
  have hi : Fin.init w = z := follows_unique (follows_of_le (Nat.le_succ n) h1) h.1
  have h2 := h1.2
  rw [simVal_castSucc, hi, h.2] at h2
  exact Option.some_ne_none _ h2.symm

omit [Countable I] [Countable J] in
theorem finishes_unique {ξ : Seed Ξ} {y : ∀ j, Block S B j} {c c' : Σ n, Fin n → I}
    (h : Finishes near B Q P c.2 ξ y) (h' : Finishes near B Q P c'.2 ξ y) : c = c' := by
  obtain ⟨n, z⟩ := c
  obtain ⟨m, z'⟩ := c'
  obtain rfl : n = m := le_antisymm (le_of_finishes h' h.1) (le_of_finishes h h'.1)
  exact congrArg (Sigma.mk n) (follows_unique h.1 h'.1)

/-! ## The simulator -/

variable (y₀ : ∀ j, Block S B j)

/-- The blocks filled in from what the simulator has read. -/
noncomputable def seen {m : ℕ} (ξ : Seed Ξ) (h : ReadData (Block S B) m) : ∀ j, Block S B j :=
  fill y₀ (ξ, ⟨m, h⟩)

/-- The indices of the blocks read. -/
abbrev readSet {m : ℕ} (h : ReadData (Block S B) m) : Set J := Set.range fun k => (h k).1

variable (near B Q P)

/-- After the data `h` the simulator wants the block `j`: it is the first unread block, in the
order given by `enc`, near the indices of a followed sequence whose earlier indices are served. -/
def Wants (enc : J → ℕ) {m : ℕ} (ξ : Seed Ξ) (h : ReadData (Block S B) m) (j : J) : Prop :=
  ∃ (n : ℕ) (z : Fin (n + 1) → I), Follows near B Q P z ξ (seen y₀ ξ h) ∧
    nearBlocks near B (Set.range (Fin.init z)) ⊆ readSet h ∧
    j ∈ nearBlocks near B (Set.range z) ∧ j ∉ readSet h ∧
    ∀ j' ∈ nearBlocks near B (Set.range z), j' ∉ readSet h → enc j ≤ enc j'

variable {near B Q P y₀} {enc : J → ℕ}

omit [Countable I] [Countable J] in
theorem wants_unique (henc : Function.Injective enc) {m : ℕ} {ξ : Seed Ξ}
    {h : ReadData (Block S B) m} {j j' : J} (hj : Wants near B Q P y₀ enc ξ h j)
    (hj' : Wants near B Q P y₀ enc ξ h j') : j = j' := by
  obtain ⟨n, z, hz, hr, hjz, hjr, hmin⟩ := hj
  obtain ⟨n', z', hz', hr', hjz', hjr', hmin'⟩ := hj'
  -- two different lengths are impossible
  have excl : ∀ (a b : ℕ) (w : Fin (a + 1) → I) (w' : Fin (b + 1) → I) (i : J), a < b →
      Follows near B Q P w ξ (seen y₀ ξ h) → Follows near B Q P w' ξ (seen y₀ ξ h) →
      i ∈ nearBlocks near B (Set.range w) → i ∉ readSet h →
      nearBlocks near B (Set.range (Fin.init w')) ⊆ readSet h → False := by
    intro a b w w' i hab hw hw' hi hir hsub
    have heq : w = fun k : Fin (a + 1) => w' (k.castLE (by omega)) :=
      follows_unique hw (follows_of_le (by omega) hw')
    refine hir (hsub (nearBlocks_mono near B ?_ hi))
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k, by omega⟩, (congrFun heq k).symm⟩
  rcases lt_trichotomy n n' with hlt | rfl | hlt
  · exact (excl n n' z z' j hlt hz hz' hjz hjr hr').elim
  · obtain rfl := follows_unique hz hz'
    exact henc (le_antisymm (hmin j' hjz' hjr') (hmin' j hjz hjr))
  · exact (excl n' n z' z j' hlt hz' hz hjz' hjr' hr).elim

omit [∀ i, StandardBorelSpace (S i)] [Countable I] [Countable J] in
theorem measurable_withData (m : ℕ) : Measurable fun q : Seed Ξ × ReadData (Block S B) m =>
    ((q.1, ⟨m, q.2⟩) : Record (Seed Ξ) (Block S B)) :=
  measurable_fst.prodMk ((measurable_sigmaMk m).comp measurable_snd)

theorem measurableSet_wants {m : ℕ} (j : J) :
    MeasurableSet {q : Seed Ξ × ReadData (Block S B) m |
      Wants near B Q P y₀ enc q.1 q.2 j} := by
  have hmem : ∀ j' : J, MeasurableSet {q : Seed Ξ × ReadData (Block S B) m | j' ∈ readSet q.2} :=
    fun j' => measurable_withData (Ξ := Ξ) (B := B) (S := S) m (measurableSet_mem_queried j')
  have hseen : Measurable fun q : Seed Ξ × ReadData (Block S B) m =>
      (q.1, seen y₀ q.1 q.2) :=
    measurable_fst.prodMk ((measurable_fill y₀).comp (measurable_withData m))
  have hset : {q : Seed Ξ × ReadData (Block S B) m | Wants near B Q P y₀ enc q.1 q.2 j} =
      ⋃ c : Σ n, Fin (n + 1) → I,
        (fun q => (q.1, seen y₀ q.1 q.2)) ⁻¹' {p | Follows near B Q P c.2 p.1 p.2} ∩
        (⋂ j' ∈ nearBlocks near B (Set.range (Fin.init c.2)), {q | j' ∈ readSet q.2}) ∩
        {_q | j ∈ nearBlocks near B (Set.range c.2)} ∩ {q | j ∈ readSet q.2}ᶜ ∩
        ⋂ j' ∈ nearBlocks near B (Set.range c.2),
          ({q | j' ∈ readSet q.2} ∪ {_q | enc j ≤ enc j'}) := by
    ext q
    simp only [Wants, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, Sigma.exists, and_assoc,
      or_iff_not_imp_left]
    rfl
  rw [hset]
  refine MeasurableSet.iUnion fun c => ((((hseen (measurableSet_follows c.2)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j' _ => hmem j')).inter
    (MeasurableSet.const _)).inter (hmem j).compl).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j' _ =>
      (hmem j').union (MeasurableSet.const _))

variable (near B Q P y₀)

open Classical in
/-- The simulator, a procedure on the blocks. -/
noncomputable def simulator (enc : J → ℕ) (henc : Function.Injective enc) :
    Procedure (Seed Ξ) (Block S B) where
  query _ ξ h := if hw : ∃ j, Wants near B Q P y₀ enc ξ h j then some hw.choose else none
  measurableSet_query m j := by
    have : {p : Seed Ξ × ReadData (Block S B) m |
        (if hw : ∃ j, Wants near B Q P y₀ enc p.1 p.2 j then some hw.choose else none) =
          some j} = {p | Wants near B Q P y₀ enc p.1 p.2 j} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      split_ifs with hw
      · rw [Option.some.injEq]
        exact ⟨fun h => h ▸ hw.choose_spec, fun h => wants_unique henc hw.choose_spec h⟩
      · exact ⟨fun h => h.elim, fun h => (hw ⟨j, h⟩).elim⟩
    rw [this]
    exact measurableSet_wants j

variable {near B Q P y₀}

theorem simulator_query_eq_some (henc : Function.Injective enc) {m : ℕ} {ξ : Seed Ξ}
    {h : ReadData (Block S B) m} {j : J}
    (hq : (simulator near B Q P y₀ enc henc).query m ξ h = some j) :
    Wants near B Q P y₀ enc ξ h j := by
  classical
  change (if hw : ∃ j, Wants near B Q P y₀ enc ξ h j then some hw.choose else none) =
    some j at hq
  split_ifs at hq with hw
  exact Option.some.inj hq ▸ hw.choose_spec

theorem not_wants_of_query_eq_none (henc : Function.Injective enc) {m : ℕ} {ξ : Seed Ξ}
    {h : ReadData (Block S B) m}
    (hq : (simulator near B Q P y₀ enc henc).query m ξ h = none) (j : J) :
    ¬Wants near B Q P y₀ enc ξ h j := by
  classical
  intro hj
  change (if hw : ∃ j, Wants near B Q P y₀ enc ξ h j then some hw.choose else none) = none at hq
  rw [dite_eq_left ⟨j, hj⟩] at hq
  exact Option.some_ne_none _ hq

/-! ## A run of the simulator -/

variable {ξ : Seed Ξ} {y : ∀ j, Block S B j} {n : ℕ} {z : Fin n → I}

omit [MeasurableSpace Ξ] [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
  [Countable I] [Countable J] in
/-- What has been read agrees with the blocks. -/
theorem seen_eq {m : ℕ} {w : Fin m → J} {j : J} (hj : j ∈ readSet (readSeq w fun k => y (w k))) :
    seen y₀ ξ (readSeq w fun k => y (w k)) j = y j :=
  fill_eq_of_mem_queried y₀ y (w := (ξ, ⟨m, readSeq w fun k => y (w k)⟩))
    (by rintro e ⟨k, rfl⟩; rfl) hj

/-- The simulator reads different blocks, all near the queries of the simulated run. -/
theorem simulator_history (henc : Function.Injective enc) (hz : Finishes near B Q P z ξ y) :
    ∀ (m : ℕ) (w : Fin m → J),
      QuerySeq (simulator near B Q P y₀ enc henc) m w ξ (fun k => y (w k)) →
      Function.Injective w ∧ ∀ k, w k ∈ nearBlocks near B (Set.range z)
  | 0, _, _ => ⟨fun a => a.elim0, fun k => k.elim0⟩
  | m + 1, w, hw => by
    have ih := simulator_history henc hz m (Fin.init w) hw.1
    have hwant := simulator_query_eq_some henc hw.2
    obtain ⟨n', z', hf, hr, hj, hjr, -⟩ := hwant
    have hf' : Follows near B Q P z' ξ y :=
      (follows_congr fun j hj => seen_eq (hr hj)).1 hf
    have hle : n' + 1 ≤ n := le_of_finishes hz hf'
    have heq : z' = fun k : Fin (n' + 1) => z (k.castLE hle) :=
      follows_unique hf' (follows_of_le hle hz.1)
    have hmem : w (Fin.last m) ∈ nearBlocks near B (Set.range z) := by
      refine nearBlocks_mono near B ?_ hj
      rintro _ ⟨k, rfl⟩
      exact ⟨k.castLE hle, (congrFun heq k).symm⟩
    have hnew : w (Fin.last m) ∉ Set.range (Fin.init w) := hjr
    have hsnoc : w = Fin.snoc (Fin.init w) (w (Fin.last m)) := (Fin.snoc_init_self w).symm
    refine ⟨?_, fun k => ?_⟩
    · rw [hsnoc]
      exact Fin.snoc_injective_of_injective ih.1 hnew
    · refine Fin.lastCases hmem (fun k => ?_) k
      exact ih.2 k

theorem simulator_stops (henc : Function.Injective enc) (hz : Finishes near B Q P z ξ y)
    (hfin : (nearBlocks near B (Set.range z)).Finite) :
    (simulator near B Q P y₀ enc henc).Stops ξ y := by
  classical
  refine ⟨hfin.toFinset.card, Option.eq_none_iff_forall_ne_some.2 fun h hh => ?_⟩
  obtain ⟨w, hw, -⟩ := (history_eq_some_iff _ ξ y _ h).1 hh
  have hrun := simulator_history henc hz _ w hw
  have : (Finset.univ.image w) ⊆ hfin.toFinset := fun j hj => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    exact hfin.mem_toFinset.2 (hrun.2 k)
  have hcard := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ hrun.1, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- At the end the simulator has read exactly blocks near the queries of the simulated run, each
once, and among them all of these. -/
theorem simulator_record (henc : Function.Injective enc) (hz : Finishes near B Q P z ξ y)
    (hfin : (nearBlocks near B (Set.range z)).Finite) :
    ∃ (m : ℕ) (w : Fin m → J),
      (simulator near B Q P y₀ enc henc).record ξ y = (ξ, ⟨m, readSeq w fun k => y (w k)⟩) ∧
      Function.Injective w ∧ Set.range w = nearBlocks near B (Set.range z) := by
  obtain ⟨m, w, hw⟩ := (stops_iff_exists_endsSeq _ ξ y).1
    (simulator_stops (y₀ := y₀) henc hz hfin)
  have hrun := simulator_history henc hz _ w hw.1
  refine ⟨m, w, record_of_endsSeq hw, hrun.1, Set.Subset.antisymm
    (Set.range_subset_iff.2 hrun.2) ?_⟩
  set h : ReadData (Block S B) m := readSeq w fun k => y (w k) with hh
  change nearBlocks near B (Set.range z) ⊆ readSet h
  -- all beginnings of `z` are served
  have served : ∀ a (ha : a ≤ n),
      nearBlocks near B (Set.range fun k : Fin a => z (k.castLE ha)) ⊆ readSet h := by
    intro a
    induction a with
    | zero =>
      rintro _ j ⟨i, ⟨k, -⟩, -⟩
      exact k.elim0
    | succ a ih =>
      intro ha j hj
      by_contra hjr
      set z' : Fin (a + 1) → I := fun k => z (k.castLE ha) with hz'
      have hfin' : (nearBlocks near B (Set.range z') \ readSet h).Finite :=
        (hfin.subset (nearBlocks_mono near B (by
          rintro _ ⟨k, rfl⟩
          exact ⟨_, rfl⟩))).subset Set.sdiff_subset
      obtain ⟨j₀, hj₀, hmin⟩ := Set.exists_min_image _ enc hfin' ⟨j, hj, hjr⟩
      have hr : nearBlocks near B (Set.range (Fin.init z')) ⊆ readSet h := ih (by omega)
      refine not_wants_of_query_eq_none henc hw.2 j₀ ⟨a, z', ?_, hr, hj₀.1, hj₀.2,
        fun j' hj' hjr' => hmin j' ⟨hj', hjr'⟩⟩
      exact (follows_congr fun j hj => (seen_eq (hr hj)).symm).1 (follows_of_le ha hz.1)
  exact served n le_rfl

/-! ## The record that the simulator produces -/

variable (near B Q P y₀)

open Classical in
/-- The simulated record as a function of the record of the simulator. -/
noncomputable def simRecord (w : Record (Seed Ξ) (Block S B)) : Record Ξ S :=
  if h : ∃ c : Σ n, Fin n → I, Finishes near B Q P c.2 w.1 (fill y₀ w) then
    (w.1.1, ⟨h.choose.1, readSeq h.choose.2
      (simVal near B Q h.choose.1 h.choose.2 (w.1.2, fill y₀ w))⟩)
  else (w.1.1, ⟨0, Fin.elim0⟩)

variable {near B Q P y₀}

omit [Countable I] [Countable J] in
theorem simRecord_of_finishes {w : Record (Seed Ξ) (Block S B)} {c : Σ n, Fin n → I}
    (hc : Finishes near B Q P c.2 w.1 (fill y₀ w)) :
    simRecord near B Q P y₀ w =
      (w.1.1, ⟨c.1, readSeq c.2 (simVal near B Q c.1 c.2 (w.1.2, fill y₀ w))⟩) := by
  have h : ∃ c : Σ n, Fin n → I, Finishes near B Q P c.2 w.1 (fill y₀ w) := ⟨c, hc⟩
  rw [simRecord, dite_eq_left h]
  obtain rfl : h.choose = c := finishes_unique h.choose_spec hc
  rfl

omit [Countable J] in
theorem measurable_simRecord : Measurable (simRecord near B Q P y₀) := by
  have hseed : Measurable fun w : Record (Seed Ξ) (Block S B) => w.1.1 :=
    measurable_fst.comp measurable_fst
  have hq : Measurable fun w : Record (Seed Ξ) (Block S B) => (w.1, fill y₀ w) :=
    measurable_fst.prodMk (measurable_fill y₀)
  refine measurable_of_countable_pieces
    (A := fun c : Σ n, Fin n → I =>
      {w : Record (Seed Ξ) (Block S B) | Finishes near B Q P c.2 w.1 (fill y₀ w)})
    (g := fun c w => (w.1.1, ⟨c.1, readSeq c.2 (simVal near B Q c.1 c.2 (w.1.2, fill y₀ w))⟩))
    (f₀ := fun w => (w.1.1, ⟨0, Fin.elim0⟩))
    (fun c => hq (measurableSet_finishes c.2)) (fun c => ?_)
    (hseed.prodMk measurable_const) (fun c w hw => simRecord_of_finishes hw)
    fun w hw => dite_eq_right fun ⟨c, hc⟩ => hw c hc
  have hl : Measurable fun w : Record (Seed Ξ) (Block S B) => (w.1.2, fill y₀ w) :=
    (measurable_snd.comp (measurable_fst (α := Seed Ξ) (β := Σ m, ReadData (Block S B) m))).prodMk
      (measurable_fill y₀)
  exact hseed.prodMk ((measurable_sigmaMk c.1).comp ((measurable_readSeq c.2).comp
    ((measurable_simVal near B Q c.1 c.2).comp hl)))

/-- The record of the simulator gives back the simulated run. -/
theorem simRecord_record (henc : Function.Injective enc) (hz : Finishes near B Q P z ξ y)
    (hfin : (nearBlocks near B (Set.range z)).Finite) :
    simRecord near B Q P y₀ ((simulator near B Q P y₀ enc henc).record ξ y) =
      (ξ.1, ⟨n, readSeq z (simVal near B Q n z (ξ.2, y))⟩) := by
  obtain ⟨m, w, hrec, -, hrange⟩ := simulator_record (y₀ := y₀) henc hz hfin
  rw [hrec]
  have hagree : ∀ j ∈ nearBlocks near B (Set.range z),
      fill y₀ ((ξ, ⟨m, readSeq w fun k => y (w k)⟩) : Record (Seed Ξ) (Block S B)) j = y j := by
    intro j hj
    rw [← hrange] at hj
    exact seen_eq (y₀ := y₀) (ξ := ξ) (y := y) (w := w) hj
  have hv := simVal_congr near B Q n z (ξ.2, fill y₀
    ((ξ, ⟨m, readSeq w fun k => y (w k)⟩) : Record (Seed Ξ) (Block S B))) (ξ.2, y)
    (fun _ _ => rfl) hagree
  rw [simRecord_of_finishes (c := ⟨n, z⟩)]
  · exact congrArg (fun v => (ξ.1, (⟨n, readSeq z v⟩ : Σ n, ReadData S n))) hv
  · change EndsSeq P z ξ.1 _
    rw [hv]
    exact hz

end HDHC.SimW1
