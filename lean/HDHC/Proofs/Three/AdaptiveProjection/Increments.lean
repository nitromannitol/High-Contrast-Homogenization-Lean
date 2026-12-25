module

public import HDHC.Proofs.Three.AdaptiveProjection.Resample

/-!
# The martingale increments of an adaptive reading

Helpers for `AdaptiveProjection.Stmt`.

A *reading* of the array is a list `L x` of distinct indices in `A` whose entry `n` depends on the
array only through the entries before it (`IsReading`). For `i ∈ L x` the increment
`incr μ F A L i x` is the change of `condMean` when `i` is added to the entries before it. The
increments add up to `condMean μ F` at the set of all entries (`sum_incr`). Their orthogonality is
in `Orthogonality.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

variable {I : Type*} [DecidableEq I] {S : I → Type*}

/-- `L x` is read from the array `x` one index after the other. -/
structure IsReading (A : Finset I) (L : (∀ i, S i) → List I) : Prop where
  nodup : ∀ x, (L x).Nodup
  subset : ∀ x, ∀ i ∈ L x, i ∈ A
  /-- The list does not change if the array changes off its entries. -/
  congr : ∀ x x', (∀ i ∈ L x, x i = x' i) → L x' = L x
  /-- The entry after `l` depends on the array only through `l`. -/
  next : ∀ x x' l i, (∀ j ∈ l, x j = x' j) → l ++ [i] <+: L x → l ++ [i] <+: L x'

/-- A finite set of indices that is determined by the values on it. -/
def IsStopping (A : Finset I) (T : (∀ i, S i) → Finset I) : Prop :=
  (∀ x, T x ⊆ A) ∧ ∀ x x', (∀ i ∈ T x, x i = x' i) → T x' = T x

omit [DecidableEq I] in
theorem isStopping_empty (A : Finset I) : IsStopping (S := S) A fun _ => ∅ :=
  ⟨fun _ => Finset.empty_subset _, fun _ _ _ => rfl⟩

theorem IsReading.isStopping {A : Finset I} {L : (∀ i, S i) → List I} (hL : IsReading A L) :
    IsStopping A fun x => (L x).toFinset :=
  ⟨fun x i hi => hL.subset x i (List.mem_toFinset.1 hi), fun x x' h =>
    congrArg List.toFinset (hL.congr x x' fun i hi => h i (List.mem_toFinset.2 hi))⟩

theorem IsStopping.biUnion {κ : Type*} {A : Finset I} {T : κ → (∀ i, S i) → Finset I}
    (s : Finset κ) (hT : ∀ k ∈ s, IsStopping A (T k)) :
    IsStopping A fun x => s.biUnion fun k => T k x :=
  ⟨fun x => Finset.biUnion_subset.2 fun k hk => (hT k hk).1 x, fun x x' h =>
    Finset.biUnion_congr rfl fun k hk =>
      (hT k hk).2 x x' fun i hi => h i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)⟩

/-- The lists of distinct elements of `A`. -/
noncomputable def lists (A : Finset I) : Finset (List I) :=
  A.powerset.biUnion fun s => s.toList.permutations.toFinset

theorem mem_lists {A : Finset I} {l : List I} (hn : l.Nodup) (hA : ∀ i ∈ l, i ∈ A) :
    l ∈ lists A := by
  refine Finset.mem_biUnion.2 ⟨l.toFinset, Finset.mem_powerset.2 fun i hi =>
    hA i (List.mem_toFinset.1 hi), ?_⟩
  rw [List.mem_toFinset, List.mem_permutations,
    List.perm_ext_iff_of_nodup hn l.toFinset.nodup_toList]
  simp

section Increment

variable [∀ i, MeasurableSpace (S i)] (μ : ∀ i, Measure (S i)) (F : (∀ i, S i) → ℝ)

/-- The change of the conditional mean when `i` is read after `l`. -/
noncomputable def step (l : List I) (i : I) (x : ∀ i, S i) : ℝ :=
  condMean μ F (insert i l.toFinset) x - condMean μ F l.toFinset x

open Classical in
/-- `1` if the reading begins with `l` and then `i`. -/
noncomputable def begins (L : (∀ i, S i) → List I) (l : List I) (i : I) (x : ∀ i, S i) : ℝ :=
  if l ++ [i] <+: L x then 1 else 0

/-- The increment of the reading `L` at the index `i`; zero if `i` is not read. -/
noncomputable def incr (A : Finset I) (L : (∀ i, S i) → List I) (i : I) (x : ∀ i, S i) : ℝ :=
  ∑ l ∈ lists A, begins L l i x * step μ F l i x

variable {μ F} {A : Finset I} {L : (∀ i, S i) → List I} {x : ∀ i, S i}

omit [DecidableEq I] in
theorem eq_of_append_singleton_prefix {M l r : List I} {i : I} (hM : M.Nodup)
    (hl : l ++ [i] <+: M) (hr : r ++ [i] <+: M) : l = r := by
  have key : ∀ l r : List I, l ++ [i] <+: M → r ++ [i] <+: M → l.length ≤ r.length → l = r := by
    intro l r hl hr hle
    have h := List.prefix_of_prefix_length_le hl hr (by simpa using hle)
    rcases List.prefix_concat_iff.1 h with h | h
    · exact List.append_cancel_right h
    · exact absurd (h.subset (show i ∈ l ++ [i] by simp))
        (fun hi => (List.nodup_append.1 (hr.sublist.nodup hM)).2.2 i hi i (by simp) rfl)
  rcases le_total l.length r.length with h | h
  exacts [key l r hl hr h, (key r l hr hl h).symm]

/-- If `l`, `i` begins the reading, the increment at `i` is the step after `l`. -/
theorem incr_eq_step (hL : IsReading A L) {l : List I} {i : I} (h : l ++ [i] <+: L x) :
    incr μ F A L i x = step μ F l i x := by
  have hn : (l ++ [i]).Nodup := h.sublist.nodup (hL.nodup x)
  have hl : l ∈ lists A := mem_lists hn.of_append_left fun j hj =>
    hL.subset x j (h.subset (List.mem_append_left _ hj))
  rw [incr, Finset.sum_eq_single_of_mem l hl]
  · rw [begins, ite_eq_left h, one_mul]
  · intro r _ hr
    rw [begins, ite_eq_right fun h' => hr (eq_of_append_singleton_prefix (hL.nodup x) h' h),
      zero_mul]

theorem incr_of_notMem {i : I} (h : i ∉ L x) : incr μ F A L i x = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [begins, ite_eq_right fun h' => h (h'.subset (by simp)), zero_mul]

/-- The increments of the entries of a beginning of the reading add up to its conditional mean. -/
theorem sum_incr_toFinset (hL : IsReading A L) {p : List I} (hp : p <+: L x) :
    ∑ i ∈ p.toFinset, incr μ F A L i x = condMean μ F p.toFinset x - condMean μ F ∅ x := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p i ih =>
    have hn : (p ++ [i]).Nodup := hp.sublist.nodup (hL.nodup x)
    have hi : i ∉ p.toFinset := fun h =>
      (List.nodup_append.1 hn).2.2 i (List.mem_toFinset.1 h) i (by simp) rfl
    have e : (p ++ [i]).toFinset = insert i p.toFinset := by
      ext j
      simp
    rw [e, Finset.sum_insert hi, ih ((List.prefix_append _ _).trans hp), incr_eq_step hL hp, step]
    ring

theorem sum_incr (hL : IsReading A L) (x : ∀ i, S i) :
    ∑ i ∈ A, incr μ F A L i x = condMean μ F (L x).toFinset x - condMean μ F ∅ x := by
  rw [← sum_incr_toFinset hL (List.prefix_refl (L x))]
  refine (Finset.sum_subset (hL.isStopping.1 x) fun i _ hi => ?_).symm
  exact incr_of_notMem (fun h => hi (List.mem_toFinset.2 h))

/-- The increments of a reading depend only on the entries of the reading. -/
theorem incr_congr (hL : IsReading A L) {x x' : ∀ i, S i} (h : ∀ j ∈ (L x).toFinset, x j = x' j)
    (i : I) : incr μ F A L i x' = incr μ F A L i x := by
  have h' : ∀ j ∈ L x, x j = x' j := fun j hj => h j (List.mem_toFinset.2 hj)
  have e := hL.congr x x' h'
  by_cases hi : i ∈ L x
  · obtain ⟨l, r, hlr⟩ := List.append_of_mem hi
    have hp : l ++ [i] <+: L x := ⟨r, by rw [hlr]; simp⟩
    rw [incr_eq_step hL hp, incr_eq_step hL (e ▸ hp : l ++ [i] <+: L x')]
    have hm : ∀ t ⊆ (L x).toFinset, condMean μ F t x' = condMean μ F t x := fun t ht =>
      (dependsOn_condMean F t fun j hj => h j (ht hj)).symm
    have h1 : insert i l.toFinset ⊆ (L x).toFinset := by
      refine Finset.insert_subset (List.mem_toFinset.2 hi) fun j hj => ?_
      exact List.mem_toFinset.2 (hp.subset (List.mem_append_left _ (List.mem_toFinset.1 hj)))
    rw [step, step, hm _ h1, hm _ ((Finset.subset_insert _ _).trans h1)]
  · rw [incr_of_notMem hi, incr_of_notMem (e.symm ▸ hi : i ∉ L x')]

/-! ## Measurability and square integrability -/

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_step (hF : Measurable F) (l : List I) (i : I) : Measurable (step μ F l i) :=
  (measurable_condMean hF _).sub (measurable_condMean hF _)

theorem memLp_step (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ)) (l : List I)
    (i : I) : MemLp (step μ F l i) 2 (Measure.infinitePi μ) :=
  (memLp_condMean hF hF2 _).sub (memLp_condMean hF hF2 _)

/-- A measurable factor bounded by one keeps square integrability. -/
theorem _root_.MeasureTheory.MemLp.boundedMul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : Measurable g) (hb : ∀ a, |g a| ≤ 1) :
    MemLp (fun a => g a * f a) 2 ν :=
  hf.of_le (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun a => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb a))

omit [∀ i, MeasurableSpace (S i)] [∀ i, IsProbabilityMeasure (μ i)] in
theorem abs_begins_le (l : List I) (i : I) : |begins L l i x| ≤ 1 := by
  unfold begins
  split_ifs <;> simp

theorem measurable_begins [Countable I] (hm : ∀ l, MeasurableSet {x | L x = l}) (l : List I)
    (i : I) : Measurable (begins L l i) := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x | l ++ [i] <+: L x} = ⋃ M : {M : List I // l ++ [i] <+: M}, {x | L x = M} := by
    ext y
    simp
  rw [this]
  exact .iUnion fun M => hm M

theorem measurable_incr [Countable I] (hF : Measurable F) (hm : ∀ l, MeasurableSet {x | L x = l})
    (i : I) : Measurable (incr μ F A L i) :=
  Finset.measurable_sum _ fun l _ => (measurable_begins hm l i).mul (measurable_step hF l i)

theorem memLp_incr [Countable I] (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (hm : ∀ l, MeasurableSet {x | L x = l}) (i : I) :
    MemLp (incr μ F A L i) 2 (Measure.infinitePi μ) :=
  memLp_finsetSum _ fun l _ =>
    (memLp_step hF hF2 l i).boundedMul (measurable_begins hm l i) fun _ => abs_begins_le l i

end Increment

end HDHC.AdaptiveProjection
