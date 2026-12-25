module

public import HDHC.Statements.Walk.WalkRecordStart
public import HDHC.Proofs.Walk.WalkRecord.Weights
public import HDHC.Proofs.Walk.WalkRecordStart.Output

/-!
# Proof of `WalkRecordStart`

Node D6.5 with a random start and a stopping set. The seed is one uniform variable on `[0,1)`. It
chooses `z` and the lengths of all lifetimes, then the start, then the steps of one path, which is
cut into lifetimes (`fullOutput`). The stopped walk makes no step from a position outside `D z`
(`stoppedOutput`); its law is the image of the law of the walk under `WalkPath.exitCutTrips`. The
procedure reads the indices of `readList`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HDHC

namespace WalkRecordStart

section Law

variable {ι V I Z : Type*} [Countable ι] [Countable V] [Countable Z] {S : I → Type*}
  {W : (∀ i, S i) → KilledWalk ι V} {ρ : ℕ → ℝ≥0∞} {α : Z → ℝ≥0∞}
  {σ : Z → (∀ i, S i) → V → ℝ≥0∞} {D : Z → Set V} {θ : ℝ} {X : ∀ i, S i}

/-- The probabilities of the first choice: the index `z` and the lengths of all lifetimes. -/
noncomputable def choiceWeight (ρ : ℕ → ℝ≥0∞) (α : Z → ℝ≥0∞) (θ : ℝ) (a : Z × List ℕ) : ℝ≥0∞ :=
  α a.1 * (ρ a.2.length * lengthsWeight θ a.2)

/-- The law of the walk that is not stopped. -/
theorem unif_fullOutput (hX : (W X).IsAdmissible) (hθ : (W X).theta = θ) (hρ : ∑' q, ρ q = 1)
    (hα : ∑' z, α z = 1) (hσ1 : ∀ z, ∑' x, σ z X x = 1) (z : Z) (x : V)
    (L : List (List (WalkStep ι V))) :
    unif {u | fullOutput W (choiceWeight ρ α θ) σ u X = some ((z, x), L)} =
      α z * σ z X x * (ρ L.length * (W X).lifetimesWeight L.length x L) := by
  have h01 := KilledWalk.theta_mem hX
  rw [hθ] at h01
  have hp : ∑' a, choiceWeight ρ α θ a = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [choiceWeight, ENNReal.tsum_mul_left, tsum_lengthsWeight h01.1 h01.2 hρ, mul_one, hα]
  have hset : {u | fullOutput W (choiceWeight ρ α θ) σ u X = some ((z, x), L)} =
      {u | sel (choiceWeight ρ α θ) u = some (z, L.map List.length) ∧
        rsc (choiceWeight ρ α θ) (z, L.map List.length) u ∈
          {u' | sel (σ z X) u' = some x ∧ rsc (σ z X) x u' ∈
            {u'' | runD W univ L.flatten.length x u'' X = some L.flatten}}} := by
    ext u
    simp only [fullOutput, walkVariable, mem_ofPred_eq, Option.bind_eq_some_iff,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨z', Ns⟩, h1, x', h2, l, h3, e⟩
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      have hlen := length_of_run _ _ _ _ h3
      obtain ⟨f1, f2⟩ := flatten_cutAt Ns l hlen
      rw [f1, f2, hlen]
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨_, h1, x, h2, L.flatten, ?_, by rw [cutAt_map_length_flatten]⟩
      rw [List.length_flatten] at h3
      exact h3
  rw [hset, unif_sel hp.le, unif_sel (hσ1 z).le, unif_run (KilledWalk.tsum_stepWeight hX),
    lifetimesWeight_eq_mul, hθ]
  simp only [choiceWeight, List.length_map]
  ring

variable [∀ i, MeasurableSpace (S i)]

theorem measurableSet_fullOutput (hsm : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hσ : ∀ z x, Measurable fun X => σ z X x) (o : Option ((Z × V) × List (List (WalkStep ι V)))) :
    MeasurableSet {q : ℝ × ∀ i, S i | fullOutput W (choiceWeight ρ α θ) σ q.1 q.2 = o} :=
  measurableSet_output hsm hσ (fun _ => univ) (fun a x l => ((a.1, x), cutAt a.2 l)) o

/-- The walk has an output almost surely, since the probabilities of the outputs add up to one. -/
theorem ae_exists_fullOutput (hsm : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hσ : ∀ z x, Measurable fun X => σ z X x) (hX : (W X).IsAdmissible) (hθ : (W X).theta = θ)
    (hρ : ∑' q, ρ q = 1) (hα : ∑' z, α z = 1) (hσ1 : ∀ z, ∑' x, σ z X x = 1) :
    ∀ᵐ u ∂unif, ∃ o, fullOutput W (choiceWeight ρ α θ) σ u X = some o := by
  have hm : ∀ o, MeasurableSet {u | fullOutput W (choiceWeight ρ α θ) σ u X = some o} := fun o =>
    (measurable_id.prodMk measurable_const : Measurable fun u : ℝ => (u, X))
      (measurableSet_fullOutput hsm hσ (some o))
  have h1 : unif (⋃ o, {u | fullOutput W (choiceWeight ρ α θ) σ u X = some o}) = 1 := by
    rw [measure_iUnion (fun o o' h => Set.disjoint_left.2 fun u h1 h2 =>
      h (Option.some_inj.1 (h1.symm.trans h2))) hm, ENNReal.tsum_prod', ENNReal.tsum_prod']
    simp only [unif_fullOutput hX hθ hρ hα hσ1, ENNReal.tsum_mul_left,
      WalkRecord.tsum_length_mul_lifetimesWeight hX hρ, mul_one, hσ1, hα]
  have h2 := (prob_compl_eq_zero_iff (MeasurableSet.iUnion hm)).2 h1
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) h2
  simpa using hu

/-- The law of the stopped walk is the image of the law of the walk. -/
theorem unif_stoppedOutput (hsm : ∀ y s, Measurable fun X => (W X).stepWeight y s)
    (hσ : ∀ z x, Measurable fun X => σ z X x) (hX : (W X).IsAdmissible) (hθ : (W X).theta = θ)
    (hρ : ∑' q, ρ q = 1) (hα : ∑' z, α z = 1) (hσ1 : ∀ z, ∑' x, σ z X x = 1) (z : Z) (x : V)
    (L : List (List (WalkStep ι V))) :
    unif {u | stoppedOutput W (choiceWeight ρ α θ) σ D u X = some ((z, x), L)} =
      α z * σ z X x * ∑' L' : {L' // WalkPath.exitCutTrips (D z) x L' = L},
        ρ L'.1.length * (W X).lifetimesWeight L'.1.length x L'.1 := by
  have h1 : unif {u | stoppedOutput W (choiceWeight ρ α θ) σ D u X = some ((z, x), L)} =
      unif (⋃ L' : {L' // WalkPath.exitCutTrips (D z) x L' = L},
        {u | fullOutput W (choiceWeight ρ α θ) σ u X = some ((z, x), L'.1)}) := by
    refine measure_congr ?_
    filter_upwards [ae_exists_fullOutput hsm hσ hX hθ hρ hα hσ1] with u ⟨⟨⟨z', x'⟩, L₀⟩, h⟩
    refine propext ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have h3 := (stoppedOutput_of_fullOutput (D := D) u X z' x' L₀ h).symm.trans h2
      obtain ⟨h4, h5⟩ := Prod.mk.inj (Option.some_inj.1 h3)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact mem_iUnion.2 ⟨⟨L₀, h5⟩, h⟩
    · obtain ⟨⟨L', rfl⟩, h3⟩ := mem_iUnion.1 h2
      exact stoppedOutput_of_fullOutput u X z x L' h3
  have hm : ∀ L' : {L' // WalkPath.exitCutTrips (D z) x L' = L},
      MeasurableSet {u | fullOutput W (choiceWeight ρ α θ) σ u X = some ((z, x), L'.1)} :=
    fun L' => (measurable_id.prodMk measurable_const : Measurable fun u : ℝ => (u, X))
      (measurableSet_fullOutput hsm hσ (some ((z, x), L'.1)))
  rw [h1, measure_iUnion (fun o o' h => Set.disjoint_left.2 fun u h1 h2 => h (Subtype.ext
    (Prod.mk.inj (Option.some_inj.1 (h1.symm.trans h2))).2)) hm, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun L' => unif_fullOutput hX hθ hρ hα hσ1 z x L'

end Law

theorem proof : WalkRecordStart.Stmt := by
  intro ι V I Z _ _ _ _ S _ W nbhd κ t hc hr hm hl ρ α init σ D hρ hα hσ hσ1 hσl
  classical
  rcases isEmpty_or_nonempty (∀ i, S i) with he | ⟨⟨X₀⟩⟩
  · exact ⟨ℝ, inferInstance, inferInstance, unif, ⟨fun _ _ _ => none, fun _ _ => by simp⟩,
      fun _ => none, fun _ => [], inferInstance, fun s => MeasurableSet.const (none = s),
      fun L => MeasurableSet.const ([] = L), fun X => he.elim X, fun X => he.elim X⟩
  have hsl := stepWeight_congr_of_nbhd hc hl
  have hsm := measurable_stepWeight hc hr hm
  set θ : ℝ := κ / (κ + 1 / t)
  have hθ : ∀ X, (W X).theta = θ := fun X => by rw [KilledWalk.theta, (hc X).1, (hc X).2]
  set p := choiceWeight ρ α θ with hp
  obtain ⟨P, arr, harr, hP⟩ := exists_procedure_of_readOn (Ξ := ℝ) X₀
    (f := readList W nbhd p init σ D) (readOn_readList hsl hσl) (measurableSet_readList hsm hσ)
  -- the output is a function of the record
  let out : Record ℝ S → Option ((Z × V) × List (List (WalkStep ι V))) :=
    fun w => stoppedOutput W p σ D w.1 (arr w)
  have hout : ∀ ξ X, out (P.record ξ X) = stoppedOutput W p σ D ξ X := fun ξ X =>
    stoppedOutput_congr hsl hσl ξ X _ fun i hi => ((hP ξ X).2.2 i hi).symm
  have houtm : ∀ o, MeasurableSet {w | out w = o} := fun o => by
    have h1 : Measurable fun w : Record ℝ S => (w.1, arr w) := measurable_fst.prodMk harr
    exact h1 (measurableSet_output (p := p) hsm hσ D
      (fun a x l => ((a.1, x), WalkPath.exitCutTrips (D a.1) x (cutAt a.2 l))) o)
  refine ⟨ℝ, inferInstance, inferInstance, unif, P, fun w => (out w).map Prod.fst,
    fun w => (out w).elim [] Prod.snd, inferInstance,
    fun s => measurableSet_comp_countable (g := Option.map Prod.fst) s houtm,
    fun L => measurableSet_comp_countable
      (g := fun o : Option ((Z × V) × List (List (WalkStep ι V))) => o.elim [] Prod.snd) L houtm,
    fun X hX z x L => ?_, fun X hX => ?_⟩
  · rw [← unif_stoppedOutput (D := D) (θ := θ) hsm hσ hX (hθ X) hρ hα (fun z => hσ1 z X hX), ← hp]
    congr 1
    ext u
    simp only [mem_ofPred_eq, hout]
    cases stoppedOutput W p σ D u X with
    | none => simp
    | some o => simp [Prod.ext_iff]
  · filter_upwards [ae_exists_fullOutput (ρ := ρ) (α := α) hsm hσ hX (hθ X) hρ hα
      (fun z => hσ1 z X hX)] with u ⟨⟨⟨z, x⟩, L⟩, ho⟩
    have hoD := stoppedOutput_of_fullOutput (D := D) u X z x L ho
    refine ⟨(hP u X).1, z, x, by rw [hout, hoD]; rfl, ?_⟩
    rw [(hP u X).2.1, hout, hoD]
    simp only [Option.elim_some, WalkPath.flatten_exitCutTrips]
    simp only [fullOutput, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ho
    obtain ⟨⟨z', Ns⟩, h1, x', h2, l, h3, e⟩ := ho
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    ext i
    rw [(flatten_cutAt Ns l (length_of_run _ _ _ _ h3)).1, hp]
    simp only [readList, h1, h2, Option.elim_some, mem_ofPred_eq, List.mem_append,
      Finset.mem_toList, mem_queryList _ _ _ _ (runD_of_run _ _ _ _ h3), mem_union,
      Finset.mem_coe, mem_iUnion, exists_prop, and_assoc]

end WalkRecordStart

end HDHC
