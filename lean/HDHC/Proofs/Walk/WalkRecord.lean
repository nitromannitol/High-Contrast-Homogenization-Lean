module

public import HDHC.Statements.Walk.WalkRecord
public import HDHC.Proofs.Walk.WalkRecord.Sampler
public import HDHC.Proofs.Walk.WalkRecord.Stream
public import HDHC.Proofs.Walk.WalkRecord.Weights
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The walk as an adaptive procedure

Target `WalkRecord.Stmt`; sketch of `WalkRecord`.

The seed is a sequence of independent uniform numbers: one for the number of lifetimes and one for
every move. At each visited terminal `y` the set `nbhd y` is read; the reading of an index may be
repeated. The event that the walk makes a given list of lifetimes is a product set in the seed; its
probability is the product of the weights, and these events have total probability one.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace WalkRecord

theorem prefix_flatMap {α β : Type*} {l l' : List α} (h : l <+: l') (f : α → List β) :
    l.flatMap f <+: l'.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

/-- **D6.5, the walk as an adaptive procedure.** -/
theorem proof : WalkRecord.Stmt := by
  intro ι V I _ _ _ S _ W nbhd κ t hk hrate hmass hloc
  refine ⟨ℕ → unitInterval, inferInstance, inferInstance,
    Measure.infinitePi fun _ => volume, inferInstance, fun ρ x hρ => ?_⟩
  rcases isEmpty_or_nonempty (∀ i, S i) with hX | ⟨⟨X₀⟩⟩
  · refine ⟨⟨fun _ _ _ => none, fun n i => by simp⟩, fun _ => [],
      ⟨fun L => ?_, fun X => (hX.false X).elim, fun X => (hX.false X).elim⟩⟩
    exact MeasurableSet.const _
  obtain ⟨smpN, hN, hNlaw⟩ := exists_sampler ℕ
  obtain ⟨smp, hsmp, hlaw⟩ := exists_sampler (Option (WalkStep ι V))
  let w : (∀ i, S i) → V → Option (WalkStep ι V) → ℝ≥0∞ := fun X => moveWeight (W X)
  let s₀ : (ℕ → unitInterval) → RunState ι V := fun ξ => initState (smpN ρ (ξ 0)) x
  let st : (ℕ → unitInterval) → (∀ i, S i) → ℕ → RunState ι V := fun ξ X =>
    stateAt smp (w X) (s₀ ξ) fun j => ξ (j + 1)
  let Q : ℕ → (ℕ → unitInterval) → (∀ i, S i) → List I := fun n ξ X =>
    (WalkPath.positions x (doneSteps (st ξ X n))).flatMap fun y => (nbhd y).toList
  -- measurability
  have hw : ∀ y m, Measurable fun X => w X y m := fun y m =>
    measurable_moveWeight hk hrate hmass y m
  have hwloc : ∀ (y : V) (X X' : ∀ i, S i), (∀ i ∈ nbhd y, X i = X' i) → w X' y = w X y := by
    intro y X X' h
    obtain ⟨h1, h2⟩ := hloc y X X' h
    exact (moveWeight_congr ((hk X).1.trans (hk X').1.symm) ((hk X).2.trans (hk X').2.symm)
      h1 fun c z => h2 c z).symm
  have hq : Measurable fun v => smpN ρ v :=
    measurable_to_countable' fun a => measurable_prodMk_left (x := ρ) (hN a)
  have hs₀ : ∀ {Z : Type} [MeasurableSpace Z] (g : Z → ℕ → unitInterval), Measurable g →
      ∀ s, MeasurableSet {z | s₀ (g z) = s} := by
    intro Z _ g hg s
    exact (hq.comp ((measurable_pi_apply 0).comp hg))
      (MeasurableSet.of_discrete (s := {q : ℕ | initState q x = s}))
  have hQmeas : ∀ n l, MeasurableSet {p : (ℕ → unitInterval) × ∀ i, S i | Q n p.1 p.2 = l} := by
    intro n l
    have h : {p : (ℕ → unitInterval) × ∀ i, S i | Q n p.1 p.2 = l} =
        ⋃ s ∈ {s : RunState ι V | (WalkPath.positions x (doneSteps s)).flatMap
          (fun y => (nbhd y).toList) = l}, {p | st p.1 p.2 n = s} := by
      ext p; simp [Q]
    rw [h]
    refine .biUnion (Set.to_countable _) fun s _ => ?_
    exact measurableSet_stateAt smp hsmp (w := fun p : (ℕ → unitInterval) × ∀ i, S i => w p.2)
      (fun y m => (hw y m).comp measurable_snd) (hs₀ _ measurable_fst)
      (fun j => (measurable_pi_apply (j + 1)).comp measurable_fst) n s
  -- the procedure
  have hpre : ∀ n ξ X, Q n ξ X <+: Q (n + 1) ξ X := by
    intro n ξ X
    refine prefix_flatMap ?_ _
    have h : doneSteps (st ξ X n) <+: doneSteps (st ξ X (n + 1)) := doneSteps_prefix _ _
    obtain ⟨r, hr⟩ := h
    rw [← hr]
    simp [WalkPath.positions]
  have hmem : ∀ (ξ : ℕ → unitInterval) (X : ∀ i, S i) (n : ℕ),
      ∀ y ∈ WalkPath.positions x (doneSteps (st ξ X n)), ∀ i ∈ nbhd y, i ∈ Q n ξ X :=
    fun ξ X n y hy i hi => List.mem_flatMap.2 ⟨y, hy, Finset.mem_toList.2 hi⟩
  have hcaus : ∀ n ξ (X X' : ∀ i, S i), (∀ j < n, ∀ i ∈ Q j ξ X, X i = X' i) →
      st ξ X' n = st ξ X n := by
    intro n ξ X X' h
    exact stateAt_congr smp (x := x) rfl n fun j hj y hy =>
      hwloc y X X' fun i hi => h j hj i (hmem ξ X j y hy i hi)
  obtain ⟨P, arr, harr, hP⟩ := exists_procedure_of_lists (Q := Q) X₀ hpre
    (fun n ξ X X' h => by simp only [Q, hcaus n ξ X X' h]) hQmeas
  let path : Record (ℕ → unitInterval) S → List (List (WalkStep ι V)) := fun r =>
    output smp (w (arr r)) (s₀ r.1) fun j => r.1 (j + 1)
  have hpath : ∀ L, MeasurableSet (path ⁻¹' {L}) := fun L =>
    measurableSet_output smp hsmp (w := fun r => w (arr r)) (fun y m => (hw y m).comp harr)
      (hs₀ _ measurable_fst) (fun j => (measurable_pi_apply (j + 1)).comp measurable_fst) L
  -- what happens when the walk has ended
  have hend : ∀ (ξ : ℕ → unitInterval) (X : ∀ i, S i) (K : ℕ), (st ξ X K).1 = 0 →
      P.Stops ξ X ∧ path (P.record ξ X) = (st ξ X K).2.2.2 ∧
        (P.record ξ X).queried = {i | i ∈ Q K ξ X} := by
    intro ξ X K hK
    have hstab : ∀ n, K ≤ n → Q n ξ X = Q K ξ X := fun n hn => by
      have h : st ξ X n = st ξ X K := stateAt_of_zero smp hK hn
      simp only [Q, h]
    obtain ⟨hstop, hqu, harrX⟩ := hP ξ X K hstab
    have hsub : ∀ j, ∀ i ∈ Q j ξ X, i ∈ Q K ξ X := by
      intro j i hi
      rcases le_total j K with h | h
      · exact (prefix_of_le hpre h ξ X).subset hi
      · rwa [hstab j h] at hi
    have hsame : ∀ n, st ξ (arr (P.record ξ X)) n = st ξ X n := fun n =>
      hcaus n ξ X _ fun j _ i hi => (harrX i (hsub j i hi)).symm
    refine ⟨hstop, ?_, hqu⟩
    have hK' : (st ξ (arr (P.record ξ X)) K).1 = 0 := by rw [hsame]; exact hK
    change output smp (w (arr (P.record ξ X))) (s₀ ξ) (fun j => ξ (j + 1)) = _
    rw [output_eq smp hK']
    exact congrArg (fun s : RunState ι V => s.2.2.2) (hsame K)
  -- the product sets
  let T : (∀ i, S i) → List (List (WalkStep ι V)) → ℕ → Set unitInterval := fun X L j =>
    Nat.casesOn j {v | smpN ρ v = L.length}
      fun j => moveSet smp (w X) (initState L.length x) (movesOf L) j
  let C : (∀ i, S i) → List (List (WalkStep ι V)) → Set (ℕ → unitInterval) := fun X L =>
    Set.pi (Finset.range ((movesOf L).length + 1)) (T X L)
  have hT : ∀ X L j, MeasurableSet (T X L j) := by
    intro X L j
    cases j with
    | zero => exact measurable_prodMk_left (x := ρ) (hN L.length)
    | succ j => exact measurableSet_moveSet smp hsmp _ _ _ _
  have hCm : ∀ X L, MeasurableSet (C X L) := fun X L =>
    .pi (Finset.countable_toSet _) fun j _ => hT X L j
  have hC : ∀ (X : ∀ i, S i) (L : List (List (WalkStep ι V))), ∀ ξ ∈ C X L,
      (st ξ X (movesOf L).length).1 = 0 ∧ (st ξ X (movesOf L).length).2.2.2 = L ∧
        WalkPath.positions x (doneSteps (st ξ X (movesOf L).length)) =
          WalkPath.positions x L.flatten := by
    intro X L ξ hξ
    have h0 : smpN ρ (ξ 0) = L.length := hξ 0 (Finset.mem_range.2 (Nat.succ_pos _))
    have hf : Follows smp (w X) (initState L.length x) (movesOf L) fun j => ξ (j + 1) :=
      (follows_iff smp).2 fun j hj => hξ (j + 1) (Finset.mem_range.2 (Nat.succ_lt_succ hj))
    have hst : st ξ X (movesOf L).length = (0, WalkPath.endpoint x L.flatten, [], L) := by
      change stateAt smp (w X) (initState (smpN ρ (ξ 0)) x) (fun j => ξ (j + 1)) _ = _
      rw [h0, stateAt_of_follows smp hf]
      exact (runMoves_movesOf x L []).trans (by rw [List.nil_append])
    rw [hst]
    exact ⟨rfl, rfl, by simp [doneSteps]⟩
  have hCpath : ∀ X L, ∀ ξ ∈ C X L, path (P.record ξ X) = L := fun X L ξ hξ =>
    (hend ξ X _ (hC X L ξ hξ).1).2.1.trans (hC X L ξ hξ).2.1
  have hCmeasure : ∀ X, (W X).IsAdmissible → ∀ L,
      Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) (C X L) =
        ρ L.length * (W X).lifetimesWeight L.length x L := by
    intro X hW L
    have hmove : ∀ y m, volume {v | smp (w X y) v = m} = w X y m := fun y m =>
      hlaw _ (tsum_moveWeight hW y) m
    rw [Measure.infinitePi_pi _ fun j _ => hT X L j, Finset.prod_range_succ', mul_comm]
    refine congrArg₂ (· * ·) (hNlaw ρ hρ _) ?_
    refine (prod_measure_moveSet smp volume hmove (initState L.length x) (movesOf L)).trans ?_
    exact movesWeight_movesOf (W X) x L []
  have hae : ∀ X, (W X).IsAdmissible →
      ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)),
        ∃ L, ξ ∈ C X L := by
    intro X hW
    have hdisj : Pairwise (Function.onFun Disjoint (C X)) := fun L L' hne =>
      Set.disjoint_left.2 fun ξ h h' => hne ((hCpath X L ξ h).symm.trans (hCpath X L' ξ h'))
    have h1 :
        Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) (⋃ L, C X L) = 1 := by
      rw [measure_iUnion hdisj (hCm X), tsum_congr (hCmeasure X hW)]
      exact tsum_length_mul_lifetimesWeight hW hρ x
    filter_upwards [(mem_ae_iff_prob_eq_one (.iUnion (hCm X))).2 h1] with ξ hξ
    exact Set.mem_iUnion.1 hξ
  refine ⟨P, path, ⟨hpath, fun X hW L => ?_, fun X hW => ?_⟩⟩
  · rw [← hCmeasure X hW L]
    refine measure_congr ?_
    filter_upwards [hae X hW] with ξ ⟨L', hL'⟩
    refine propext ⟨fun h => ?_, fun h => hCpath X L ξ h⟩
    have h' : L' = L := (hCpath X L' ξ hL').symm.trans h
    exact h' ▸ hL'
  · filter_upwards [hae X hW] with ξ ⟨L, hL⟩
    obtain ⟨hK, -, hpos⟩ := hC X L ξ hL
    obtain ⟨hstop, -, hqu⟩ := hend ξ X _ hK
    refine ⟨hstop, ?_⟩
    rw [hqu, hCpath X L ξ hL]
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, exists_prop, Q, hpos,
      List.mem_flatMap, Finset.mem_toList]

end WalkRecord

end HDHC
