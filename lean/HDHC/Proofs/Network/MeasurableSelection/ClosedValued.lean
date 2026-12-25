module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# A Borel selector for a map with closed values

Helper for `MeasurableSelection.Stmt`.

Let `K` map a measurable space to the closed subsets of a complete separable metric space, and let
`{y | K y ∩ C ≠ ∅}` be measurable for every closed set `C`. Then `K` has a measurable selector.
It is the limit of points `q (k n)` of a dense sequence `q`, where `k n` is the first index such
that the closed ball of radius `2⁻ⁿ` around `q k` meets the part of `K y` that lies in the balls
chosen before.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace HDHC.SelectionN2

variable {Y Z : Type*} [MetricSpace Z]

/-- The intersection of the closed balls chosen so far; the last choice is the head of the list,
and the choice number `n` has the radius `2⁻ⁿ`. -/
def ballChain (q : ℕ → Z) : List ℕ → Set Z
  | [] => univ
  | k :: L => ballChain q L ∩ closedBall (q k) ((1 / 2) ^ L.length)

theorem isClosed_ballChain (q : ℕ → Z) : ∀ L, IsClosed (ballChain q L)
  | [] => isClosed_univ
  | _ :: L => (isClosed_ballChain q L).inter isClosed_closedBall

variable (K : Y → Set Z) (q : ℕ → Z)

open Classical in
/-- The first admissible index after the choices `L`, and `0` if there is none. -/
noncomputable def nextIndex (y : Y) (L : List ℕ) : ℕ :=
  if h : ∃ k, (K y ∩ ballChain q (k :: L)).Nonempty then Nat.find h else 0

/-- The list of the first `n` indices, the last one first. -/
noncomputable def indexPath (y : Y) : ℕ → List ℕ
  | 0 => []
  | n + 1 => nextIndex K q y (indexPath y n) :: indexPath y n

theorem length_indexPath (y : Y) : ∀ n, (indexPath K q y n).length = n
  | 0 => rfl
  | n + 1 => by rw [indexPath, List.length_cons, length_indexPath y n]

variable {K q}

theorem nonempty_indexPath (hq : DenseRange q) {y : Y} (hy : (K y).Nonempty) :
    ∀ n, (K y ∩ ballChain q (indexPath K q y n)).Nonempty
  | 0 => by simpa [indexPath, ballChain] using hy
  | n + 1 => by
    classical
    have h : ∃ k, (K y ∩ ballChain q (k :: indexPath K q y n)).Nonempty := by
      obtain ⟨w, hw, hwc⟩ := nonempty_indexPath hq hy n
      obtain ⟨k, hk⟩ := hq.exists_dist_lt w
        (show (0 : ℝ) < (1 / 2) ^ (indexPath K q y n).length by positivity)
      exact ⟨k, w, hw, hwc, hk.le⟩
    rw [indexPath, nextIndex, dite_eq_left h]
    exact Nat.find_spec h

theorem ballChain_indexPath_antitone (y : Y) : Antitone fun n => ballChain q (indexPath K q y n) :=
  antitone_nat_of_succ_le fun _ => inter_subset_left

variable [MeasurableSpace Y]

theorem measurable_nextIndex
    (hK : ∀ C : Set Z, IsClosed C → MeasurableSet {y | (K y ∩ C).Nonempty}) (L : List ℕ) :
    Measurable fun y => nextIndex K q y L := by
  classical
  have hE : ∀ k, MeasurableSet {y | (K y ∩ ballChain q (k :: L)).Nonempty} := fun k =>
    hK _ (isClosed_ballChain q _)
  have htot : ∀ y, ∃ k, (K y ∩ ballChain q (k :: L)).Nonempty ∨
      (k = 0 ∧ ¬∃ j, (K y ∩ ballChain q (j :: L)).Nonempty) := by
    intro y
    by_cases h : ∃ j, (K y ∩ ballChain q (j :: L)).Nonempty
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  have heq : (fun y => nextIndex K q y L) = fun y => Nat.find (htot y) := by
    funext y
    unfold nextIndex
    split_ifs with h
    · exact Nat.find_congr' fun {k} => ⟨Or.inl, fun hk => hk.resolve_right fun h' => h'.2 h⟩
    · exact ((Nat.find_eq_zero _).2 (Or.inr ⟨rfl, h⟩)).symm
  rw [heq]
  refine measurable_find htot fun k => ?_
  exact (hE k).union (measurableSet_setOfPred.2 <| measurable_const.and
    (Measurable.exists fun j => measurableSet_setOfPred.1 (hE j)).not)

theorem measurableSet_indexPath
    (hK : ∀ C : Set Z, IsClosed C → MeasurableSet {y | (K y ∩ C).Nonempty}) :
    ∀ (n : ℕ) (L : List ℕ), MeasurableSet {y | indexPath K q y n = L}
  | 0, L => MeasurableSet.const ([] = L)
  | n + 1, [] => by simp [indexPath]
  | n + 1, k :: L => by
    have h : {y | indexPath K q y (n + 1) = k :: L} =
        {y | indexPath K q y n = L} ∩ (fun y => nextIndex K q y L) ⁻¹' {k} := by
      ext y
      simp only [indexPath, List.cons.injEq, mem_ofPred_eq, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h2 ▸ h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1 ▸ h2, h1⟩
    rw [h]
    exact (measurableSet_indexPath hK n L).inter
      (measurable_nextIndex hK L (measurableSet_singleton k))

theorem measurable_indexPath_head
    (hK : ∀ C : Set Z, IsClosed C → MeasurableSet {y | (K y ∩ C).Nonempty}) (n : ℕ) :
    Measurable fun y => (indexPath K q y n).headI := by
  refine measurable_to_countable' fun k => ?_
  have h : (fun y => (indexPath K q y n).headI) ⁻¹' {k} =
      ⋃ L ∈ {L : List ℕ | L.headI = k}, {y | indexPath K q y n = L} := by
    ext y
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun L _ => measurableSet_indexPath hK n L

/-- A map with closed values in a complete separable metric space, for which the sets
`{y | K y ∩ C ≠ ∅}`, `C` closed, are measurable, has a measurable selector. -/
theorem exists_measurable_selector [CompleteSpace Z] [SeparableSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] (K : Y → Set Z) (hc : ∀ y, IsClosed (K y))
    (hK : ∀ C : Set Z, IsClosed C → MeasurableSet {y | (K y ∩ C).Nonempty}) :
    ∃ s : Y → Z, Measurable s ∧ ∀ y, (K y).Nonempty → s y ∈ K y := by
  classical
  set q := denseSeq Z with hqdef
  have hq : DenseRange q := denseRange_denseSeq Z
  have hD : MeasurableSet {y | (K y).Nonempty} := by
    simpa using hK univ isClosed_univ
  let f : ℕ → Y → Z := fun n y =>
    if (K y).Nonempty then q (indexPath K q y (n + 1)).headI else q 0
  have hf : ∀ n, Measurable (f n) := fun n =>
    Measurable.ite hD ((measurable_from_nat (f := q)).comp (measurable_indexPath_head hK (n + 1)))
      measurable_const
  -- the chosen points are close to the points of `K y` that survive the later choices
  have hmem : ∀ y, (K y).Nonempty → ∀ n m, n < m →
      ∀ w ∈ ballChain q (indexPath K q y m), dist w (f n y) ≤ (1 / 2) ^ n := by
    intro y hy n m hnm w hw
    have h1 := ballChain_indexPath_antitone (K := K) (q := q) y (Nat.succ_le_of_lt hnm) hw
    have h2 := h1.2
    rw [length_indexPath] at h2
    simpa only [f, ite_eq_left hy, indexPath, List.headI_cons, mem_closedBall] using h2
  have hlim : ∀ y, ∃ z, Tendsto (fun n => f n y) atTop (𝓝 z) := by
    intro y
    by_cases hy : (K y).Nonempty
    · refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num)
        fun n => ?_)
      obtain ⟨w, -, hw⟩ := nonempty_indexPath hq hy (n + 2)
      have h1 := hmem y hy n (n + 2) (by omega) w hw
      have h2 := hmem y hy (n + 1) (n + 2) (by omega) w hw
      refine (dist_triangle_left _ _ w).trans ((add_le_add h1 h2).trans ?_)
      have h3 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      rw [pow_succ]
      linarith
    · exact ⟨q 0, by simp [f, hy]⟩
  choose s hs using hlim
  refine ⟨s, measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 hs), fun y hy => ?_⟩
  choose w hwK hw using fun n => nonempty_indexPath (K := K) hq hy n
  refine (hc y).mem_of_tendsto (b := atTop) (f := fun n => w (n + 1)) ?_
    (Eventually.of_forall fun n => hwK (n + 1))
  refine (hs y).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
  rw [dist_comm]
  exact hmem y hy n (n + 1) n.lt_succ_self _ (hw (n + 1))

end HDHC.SelectionN2
