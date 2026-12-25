module

public import HDHC.Proofs.Three.AdaptiveProjection.Increments

/-!
# Orthogonality of the increments of an adaptive reading

Helpers for `AdaptiveProjection.Stmt`. A step after `r` at `j` is orthogonal to everything that is
known from `r` and a stopping set that does not contain `j` (`integral_stop_mul_prefix_mul_step`).
Hence the increments at different indices are orthogonal (`integral_incr_mul_incr`), `E[F · incr i]
= E[incr i ²]` (`integral_mul_incr`), and a function known at a stopping set pairs with `F` as with
the conditional mean there.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, S i) → ℝ}
  {A : Finset I} {L : (∀ i, S i) → List I}

/-! ## Orthogonality -/

/-- The mean over the fresh index `j` of the step is zero: a step after `r` is orthogonal to every
function of `r` and of other indices than `j`. -/
theorem integral_mul_step (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    {g : (∀ i, S i) → ℝ} (hg2 : MemLp g 2 (Measure.infinitePi μ)) {u : Finset I}
    (hu : DependsOn g (u : Set I)) {r : List I} {j : I} (hr : r.toFinset ⊆ u) (hj : j ∉ u) :
    ∫ x, g x * step μ F r j x ∂Measure.infinitePi μ = 0 := by
  have h := (integral_mul_condMean hF2 hg2 hu).1 (insert j r.toFinset)
  rw [Finset.inter_insert_of_notMem hj, Finset.inter_eq_right.2 hr] at h
  have hi : ∀ t, Integrable (fun x => g x * condMean μ F t x) (Measure.infinitePi μ) := fun t =>
    hg2.integrable_mul (memLp_condMean hF hF2 t)
  simp only [step, mul_sub]
  rw [integral_sub (hi _) (hi _), h, sub_self]

open Classical in
/-- A function of what is known at a stopping set `T`, of the event that the reading begins with
`r`, `j`, and `j` not in `T`: the step at `j` is orthogonal to it. -/
theorem integral_stop_mul_prefix_mul_step [Countable I] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hL : IsReading A L)
    (hm : ∀ l, MeasurableSet {x | L x = l}) {T : (∀ i, S i) → Finset I} (hT : IsStopping A T)
    {t : Finset I} (htm : MeasurableSet {x | T x = t}) {H : (∀ i, S i) → ℝ}
    (hH2 : MemLp H 2 (Measure.infinitePi μ))
    {r : List I} {j : I} (hjt : j ∉ t)
    (hH : ∀ x x', T x = t → (∀ i ∈ t ∪ r.toFinset, x i = x' i) → H x = H x') :
    ∫ x, (if T x = t then H x else 0) * (begins L r j x * step μ F r j x)
      ∂Measure.infinitePi μ = 0 := by
  by_cases hjr : j ∈ r
  · -- then `r`, `j` is never a beginning
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have : ¬ r ++ [j] <+: L x := fun h =>
      (List.nodup_append.1 (h.sublist.nodup (hL.nodup x))).2.2 j hjr j (by simp) rfl
    simp [begins, this]
  let g : (∀ i, S i) → ℝ := fun x => begins L r j x * if T x = t then H x else 0
  have hg2 : MemLp g 2 (Measure.infinitePi μ) := by
    refine MemLp.boundedMul ?_ (measurable_begins hm r j) fun _ => abs_begins_le r j
    refine hH2.of_le ?_ (.of_forall fun x => by split_ifs <;> simp)
    exact (hH2.aestronglyMeasurable.indicator htm).congr (.of_forall fun x => by
      simp [Set.indicator_apply])
  have hu : DependsOn g (↑(t ∪ r.toFinset) : Set I) := by
    intro x x' h
    have h' : ∀ i ∈ t ∪ r.toFinset, x i = x' i := h
    have hr : ∀ i ∈ r, x i = x' i := fun i hi =>
      h' i (Finset.mem_union_right _ (List.mem_toFinset.2 hi))
    have hb : begins L r j x = begins L r j x' := by
      have : r ++ [j] <+: L x ↔ r ++ [j] <+: L x' :=
        ⟨hL.next x x' r j hr, hL.next x' x r j fun i hi => (hr i hi).symm⟩
      simp only [begins, this]
    have hTt : T x = t ↔ T x' = t := by
      constructor
      · intro e
        rw [hT.2 x x' fun i hi => h' i (Finset.mem_union_left _ (e ▸ hi)), e]
      · intro e
        rw [hT.2 x' x fun i hi => (h' i (Finset.mem_union_left _ (e ▸ hi))).symm, e]
    by_cases e : T x = t
    · simp only [g, hb, ite_eq_left e, ite_eq_left (hTt.1 e), hH x x' e h']
    · simp only [g, hb, ite_eq_right e, ite_eq_right (mt hTt.2 e)]
  have hj : j ∉ t ∪ r.toFinset := by simp [hjt, hjr]
  have := integral_mul_step hF hF2 hg2 hu Finset.subset_union_right hj
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) this
  simp only [g]
  ring

omit [∀ i, MeasurableSpace (S i)] [∀ i, IsProbabilityMeasure (μ i)] in
/-- Splitting by the value of a stopping set. -/
theorem sum_powerset_ite {T : (∀ i, S i) → Finset I} (hT : IsStopping A T) (x : ∀ i, S i)
    (f : Finset I → ℝ) : ∑ t ∈ A.powerset, (if T x = t then f t else 0) = f (T x) := by
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_powerset.2 (hT.1 x))

open Classical in
/-- The increment at `i` is orthogonal to the functions known at a stopping set that does not
contain `i`. -/
theorem integral_mul_incr_of_notMem [Countable I] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hL : IsReading A L)
    (hm : ∀ l, MeasurableSet {x | L x = l}) {T : (∀ i, S i) → Finset I} (hT : IsStopping A T)
    (htm : ∀ t, MeasurableSet {x | T x = t}) {H : (∀ i, S i) → ℝ}
    (hH2 : MemLp H 2 (Measure.infinitePi μ))
    (hH : ∀ x x', (∀ i ∈ T x, x i = x' i) → H x = H x') (i : I) :
    ∫ x, H x * (if i ∈ T x then 0 else incr μ F A L i x) ∂Measure.infinitePi μ = 0 := by
  set Q := Measure.infinitePi μ
  let K : Finset I → List I → (∀ i, S i) → ℝ := fun t l x =>
    if i ∈ t then 0 else (if T x = t then H x else 0) * (begins L l i x * step μ F l i x)
  have hK : ∀ t l, Integrable (K t l) Q := by
    intro t l
    by_cases hit : i ∈ t
    · simp only [K, ite_eq_left hit]
      exact integrable_zero _ _ _
    simp only [K, ite_eq_right hit]
    refine MemLp.integrable_mul (p := 2) (q := 2) ?_
      ((memLp_step hF hF2 l i).boundedMul (measurable_begins hm l i) fun _ => abs_begins_le l i)
    refine hH2.of_le ?_ (.of_forall fun x => by split_ifs <;> simp)
    exact (hH2.aestronglyMeasurable.indicator (htm t)).congr (.of_forall fun x => by
      simp [Set.indicator_apply])
  have h0 : ∀ t l, ∫ x, K t l x ∂Q = 0 := by
    intro t l
    by_cases hit : i ∈ t
    · simp [K, hit]
    simp only [K, ite_eq_right hit]
    exact integral_stop_mul_prefix_mul_step hF hF2 hL hm hT (htm t) hH2 hit
      fun x x' e h => hH x x' fun k hk => h k (Finset.mem_union_left _ (e ▸ hk))
  have e : ∀ x, H x * (if i ∈ T x then 0 else incr μ F A L i x) =
      ∑ t ∈ A.powerset, ∑ l ∈ lists A, K t l x := by
    intro x
    have h1 : ∀ t, ∑ l ∈ lists A, K t l x =
        if T x = t then (if i ∈ t then 0 else H x * incr μ F A L i x) else 0 := by
      intro t
      simp only [K]
      by_cases hit : i ∈ t
      · simp [hit]
      by_cases e : T x = t
      · simp only [ite_eq_right hit, ite_eq_left e, incr, Finset.mul_sum]
      · simp [hit, e]
    simp only [h1]
    rw [sum_powerset_ite hT x fun t => if i ∈ t then 0 else H x * incr μ F A L i x, mul_ite,
      mul_zero]
  simp only [e]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun l _ => hK t l]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_finsetSum _ fun l _ => hK t l]
  exact Finset.sum_eq_zero fun l _ => h0 t l

open Classical in
/-- Increments at different indices are orthogonal, also after a stopping set. -/
theorem integral_incr_mul_incr [Countable I] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hL : IsReading A L)
    (hm : ∀ l, MeasurableSet {x | L x = l}) {T : (∀ i, S i) → Finset I} (hT : IsStopping A T)
    (htm : ∀ t, MeasurableSet {x | T x = t}) {i j : I} (hij : i ≠ j) :
    ∫ x, (if i ∈ T x then 0 else incr μ F A L i x) * (if j ∈ T x then 0 else incr μ F A L j x)
      ∂Measure.infinitePi μ = 0 := by
  set Q := Measure.infinitePi μ
  let a : List I → I → (∀ i, S i) → ℝ := fun l i x => begins L l i x * step μ F l i x
  have ha : ∀ l i, MemLp (a l i) 2 Q := fun l i =>
    (memLp_step hF hF2 l i).boundedMul (measurable_begins hm l i) fun _ => abs_begins_le l i
  let K : Finset I → List I → List I → (∀ i, S i) → ℝ := fun t l r x =>
    if i ∈ t ∨ j ∈ t then 0 else if T x = t then a l i x * a r j x else 0
  have hK : ∀ t l r, Integrable (K t l r) Q := by
    intro t l r
    by_cases h : i ∈ t ∨ j ∈ t
    · simp only [K, ite_eq_left h]
      exact integrable_zero _ _ _
    simp only [K, ite_eq_right h]
    exact (((ha l i).integrable_mul (ha r j)).indicator (htm t)).congr (.of_forall fun x => by
      simp [Set.indicator_apply])
  -- the case of a first index read before the second
  have before : ∀ (t : Finset I) (l r : List I) (i j : I), i ∉ t → j ∉ t → l ++ [i] <+: r →
      ∫ x, (if T x = t then a l i x * a r j x else 0) ∂Q = 0 := by
    intro t l r i j hit hjt hlr
    have h := integral_stop_mul_prefix_mul_step (H := step μ F l i) hF hF2 hL hm hT (htm t)
      (memLp_step hF hF2 l i) (r := r) hjt fun x x' _ h => by
        have hs : ∀ s ⊆ r.toFinset, condMean μ F s x = condMean μ F s x' := fun s hs =>
          dependsOn_condMean F s fun k hk => h k (Finset.mem_union_right _ (hs hk))
        have h1 : insert i l.toFinset ⊆ r.toFinset := by
          refine Finset.insert_subset (List.mem_toFinset.2 (hlr.subset (by simp))) fun k hk => ?_
          exact List.mem_toFinset.2 (hlr.subset (List.mem_append_left _ (List.mem_toFinset.1 hk)))
        rw [step, step, hs _ h1, hs _ ((Finset.subset_insert _ _).trans h1)]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h
    change (if T x = t then a l i x * a r j x else 0) =
      (if T x = t then step μ F l i x else 0) * a r j x
    by_cases e : T x = t
    swap
    · simp [e]
    simp only [ite_eq_left e, a]
    by_cases hb : r ++ [j] <+: L x
    swap
    · simp [begins, hb]
    have : begins L l i x = 1 := by
      rw [begins, ite_eq_left (hlr.trans ((List.prefix_append _ _).trans hb))]
    rw [this, one_mul]
  have h0 : ∀ t l r, ∫ x, K t l r x ∂Q = 0 := by
    intro t l r
    by_cases h : i ∈ t ∨ j ∈ t
    · simp [K, h]
    simp only [K, ite_eq_right h]
    rw [not_or] at h
    by_cases h1 : l ++ [i] <+: r
    · exact before t l r i j h.1 h.2 h1
    by_cases h2 : r ++ [j] <+: l
    · simp only [mul_comm (a l i _)]
      exact before t r l j i h.2 h.1 h2
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have : ¬ (l ++ [i] <+: L x ∧ r ++ [j] <+: L x) := by
      rintro ⟨hl, hr⟩
      rcases List.prefix_or_prefix_of_prefix hl hr with h | h
      · rcases List.prefix_concat_iff.1 h with h | h
        · exact hij (by simpa using (List.append_inj' h rfl).2)
        · exact h1 h
      · rcases List.prefix_concat_iff.1 h with h | h
        · exact hij (by simpa using (List.append_inj' h rfl).2.symm)
        · exact h2 h
    rcases not_and_or.1 this with h | h <;> simp [a, begins, h]
  have e : ∀ x, (if i ∈ T x then 0 else incr μ F A L i x) *
        (if j ∈ T x then 0 else incr μ F A L j x) =
      ∑ t ∈ A.powerset, ∑ l ∈ lists A, ∑ r ∈ lists A, K t l r x := by
    intro x
    have h1 : ∀ t, ∑ l ∈ lists A, ∑ r ∈ lists A, K t l r x = if T x = t then
        (if i ∈ t ∨ j ∈ t then 0 else incr μ F A L i x * incr μ F A L j x) else 0 := by
      intro t
      simp only [K]
      by_cases h : i ∈ t ∨ j ∈ t
      · simp [h]
      by_cases e : T x = t
      · simp only [ite_eq_right h, ite_eq_left e, incr, Finset.sum_mul_sum, a]
      · simp [h, e]
    simp only [h1]
    rw [sum_powerset_ite hT x fun t =>
      if i ∈ t ∨ j ∈ t then 0 else incr μ F A L i x * incr μ F A L j x]
    by_cases hi : i ∈ T x <;> by_cases hj : j ∈ T x <;> simp [hi, hj]
  simp only [e]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun r _ => hK t l r]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun r _ => hK t l r]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_finsetSum _ fun r _ => hK t l r]
  exact Finset.sum_eq_zero fun r _ => h0 t l r

/-- `E[F · incr i] = E[incr i ²]`. -/
theorem integral_mul_incr [Countable I] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hL : IsReading A L)
    (hm : ∀ l, MeasurableSet {x | L x = l}) (i : I) :
    ∫ x, F x * incr μ F A L i x ∂Measure.infinitePi μ =
      ∫ x, incr μ F A L i x ^ 2 ∂Measure.infinitePi μ := by
  classical
  set Q := Measure.infinitePi μ
  let a : List I → (∀ i, S i) → ℝ := fun l x => begins L l i x * step μ F l i x
  have ha : ∀ l, MemLp (a l) 2 Q := fun l =>
    (memLp_step hF hF2 l i).boundedMul (measurable_begins hm l i) fun _ => abs_begins_le l i
  have hFi : MemLp (incr μ F A L i) 2 Q := memLp_incr hF hF2 hm i
  have key : ∀ l, ∫ x, a l x * F x ∂Q = ∫ x, a l x * step μ F l i x ∂Q := by
    intro l
    have hu : DependsOn (a l) (↑(insert i l.toFinset) : Set I) := by
      intro x x' h
      have h' : ∀ k ∈ insert i l.toFinset, x k = x' k := h
      have hl : ∀ k ∈ l, x k = x' k := fun k hk =>
        h' k (Finset.mem_insert_of_mem (List.mem_toFinset.2 hk))
      have hb : begins L l i x = begins L l i x' := by
        have : l ++ [i] <+: L x ↔ l ++ [i] <+: L x' :=
          ⟨hL.next x x' l i hl, hL.next x' x l i fun k hk => (hl k hk).symm⟩
        simp only [begins, this]
      have hs : ∀ s ⊆ insert i l.toFinset, condMean μ F s x = condMean μ F s x' := fun s hs =>
        dependsOn_condMean F s fun k hk => h' k (hs hk)
      simp only [a, step, hb, hs _ le_rfl, hs _ (Finset.subset_insert _ _)]
    rw [(integral_mul_condMean hF2 (ha l) hu).2]
    -- the mean over `l` is orthogonal to the step
    have h0 : ∫ x, a l x * condMean μ F l.toFinset x ∂Q = 0 := by
      have h := integral_stop_mul_prefix_mul_step (H := condMean μ F l.toFinset)
        (T := fun _ => ∅) (t := ∅) hF hF2 hL hm (isStopping_empty A)
        (by simp) (memLp_condMean hF hF2 _) (r := l) (j := i) (Finset.notMem_empty i)
        fun x x' _ h => dependsOn_condMean F _ fun k hk => h k (Finset.mem_union_right _ hk)
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h
      simp only [a, ite_true]
      ring
    have hint : ∀ t, Integrable (fun x => a l x * condMean μ F t x) Q := fun t =>
      (ha l).integrable_mul (memLp_condMean hF hF2 t)
    rw [← sub_eq_zero, ← integral_sub (hint _)]
    · rw [← h0, ← sub_eq_zero, ← integral_sub _ (hint _)]
      · refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
        simp only [step, Pi.zero_apply]
        ring
      · exact (hint (insert i l.toFinset)).sub ((ha l).integrable_mul (memLp_step hF hF2 l i))
    · exact (ha l).integrable_mul (memLp_step hF hF2 l i)
  have e1 : ∀ x, F x * incr μ F A L i x = ∑ l ∈ lists A, a l x * F x := by
    intro x
    rw [mul_comm, incr, Finset.sum_mul]
  have e2 : ∀ x, incr μ F A L i x ^ 2 = ∑ l ∈ lists A, a l x * step μ F l i x := by
    intro x
    rw [pow_two]
    nth_rw 1 [incr]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l ++ [i] <+: L x
    · rw [incr_eq_step hL h]
    · simp [a, begins, h]
  simp only [e1, e2]
  have i1 : ∀ l, Integrable (fun x => a l x * F x) Q := fun l => (ha l).integrable_mul hF2
  have i2 : ∀ l, Integrable (fun x => a l x * step μ F l i x) Q := fun l =>
    (ha l).integrable_mul (memLp_step hF hF2 l i)
  rw [integral_finsetSum _ fun l _ => i1 l, integral_finsetSum _ fun l _ => i2 l]
  exact Finset.sum_congr rfl fun l _ => key l

open Classical in
/-- The second moment of the sum of the increments after a stopping set is at most the sum of the
second moments of the increments. -/
theorem integral_sq_sum_incr_le [Countable I] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hL : IsReading A L)
    (hm : ∀ l, MeasurableSet {x | L x = l}) {T : (∀ i, S i) → Finset I} (hT : IsStopping A T)
    (htm : ∀ t, MeasurableSet {x | T x = t}) :
    ∫ x, (∑ i ∈ A, if i ∈ T x then 0 else incr μ F A L i x) ^ 2 ∂Measure.infinitePi μ ≤
      ∑ i ∈ A, ∫ x, incr μ F A L i x ^ 2 ∂Measure.infinitePi μ := by
  set Q := Measure.infinitePi μ
  let b : I → (∀ i, S i) → ℝ := fun i x => if i ∈ T x then 0 else incr μ F A L i x
  have hTm : ∀ i, MeasurableSet {x | i ∈ T x} := by
    intro i
    have : {x | i ∈ T x} = ⋃ t ∈ A.powerset.filter (i ∈ ·), {x | T x = t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
        exists_prop]
      exact ⟨fun h => ⟨_, ⟨hT.1 x, h⟩, rfl⟩, fun ⟨t, ⟨_, h⟩, e⟩ => e ▸ h⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun t _ => htm t
  have hb : ∀ i, MemLp (b i) 2 Q := fun i => by
    refine (memLp_incr hF hF2 hm i (A := A)).of_le ?_
      (.of_forall fun x => by simp only [b]; split_ifs <;> simp)
    exact (Measurable.ite (hTm i) measurable_const (measurable_incr hF hm i)).aestronglyMeasurable
  have hint : ∀ i j, Integrable (fun x => b i x * b j x) Q := fun i j =>
    (hb i).integrable_mul (hb j)
  have e : ∀ x, (∑ i ∈ A, b i x) ^ 2 = ∑ i ∈ A, ∑ j ∈ A, b i x * b j x := fun x => by
    rw [pow_two, Finset.sum_mul_sum]
  change ∫ x, (∑ i ∈ A, b i x) ^ 2 ∂Q ≤ _
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.sum_eq_single_of_mem i hi
    fun j _ hj => integral_incr_mul_incr hF hF2 hL hm hT htm hj.symm]
  refine integral_mono (hint i i) (memLp_incr hF hF2 hm i).integrable_sq fun x => ?_
  simp only
  split_ifs
  · simpa using sq_nonneg (incr μ F A L i x)
  · exact (pow_two _).ge

/-- A function known at a stopping set `T` pairs with `F` as with the conditional mean at `T`. -/
theorem integral_mul_eq_integral_mul_condMean_stopping [Countable I] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) {T : (∀ i, S i) → Finset I} (hT : IsStopping A T)
    (htm : ∀ t, MeasurableSet {x | T x = t}) {H : (∀ i, S i) → ℝ}
    (hH2 : MemLp H 2 (Measure.infinitePi μ))
    (hH : ∀ x x', (∀ i ∈ T x, x i = x' i) → H x = H x') :
    ∫ x, H x * F x ∂Measure.infinitePi μ =
      ∫ x, H x * condMean μ F (T x) x ∂Measure.infinitePi μ := by
  classical
  set Q := Measure.infinitePi μ
  let h : Finset I → (∀ i, S i) → ℝ := fun t x => if T x = t then H x else 0
  have hh : ∀ t, MemLp (h t) 2 Q := fun t => by
    refine hH2.of_le ?_ (.of_forall fun x => by simp only [h]; split_ifs <;> simp)
    exact (hH2.aestronglyMeasurable.indicator (htm t)).congr (.of_forall fun x => by
      simp [h, Set.indicator_apply])
  have hdep : ∀ t, DependsOn (h t) (t : Set I) := by
    intro t x x' hx
    have hx' : ∀ i ∈ t, x i = x' i := hx
    have hTt : T x = t ↔ T x' = t := by
      constructor
      · intro e
        rw [hT.2 x x' fun i hi => hx' i (e ▸ hi), e]
      · intro e
        rw [hT.2 x' x fun i hi => (hx' i (e ▸ hi)).symm, e]
    by_cases e : T x = t
    · simp only [h, ite_eq_left e, ite_eq_left (hTt.1 e), hH x x' fun i hi => hx' i (e ▸ hi)]
    · simp only [h, ite_eq_right e, ite_eq_right (mt hTt.2 e)]
  have e1 : ∀ x, H x * F x = ∑ t ∈ A.powerset, h t x * F x := fun x => by
    simp only [h, ite_mul, zero_mul]
    rw [sum_powerset_ite hT x fun _ => H x * F x]
  have e2 : ∀ x, H x * condMean μ F (T x) x =
      ∑ t ∈ A.powerset, h t x * condMean μ F t x := fun x => by
    simp only [h, ite_mul, zero_mul]
    rw [sum_powerset_ite hT x fun t => H x * condMean μ F t x]
  have i1 : ∀ t, Integrable (fun x => h t x * F x) Q := fun t => (hh t).integrable_mul hF2
  have i2 : ∀ t, Integrable (fun x => h t x * condMean μ F t x) Q := fun t =>
    (hh t).integrable_mul (memLp_condMean hF hF2 t)
  simp only [e1, e2]
  rw [integral_finsetSum _ fun t _ => i1 t, integral_finsetSum _ fun t _ => i2 t]
  exact Finset.sum_congr rfl fun t _ => (integral_mul_condMean hF2 (hh t) (hdep t)).2

end HDHC.AdaptiveProjection
