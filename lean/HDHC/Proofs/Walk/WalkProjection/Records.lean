module

public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Proofs.Walk.WalkProjection.Record
public import HDHC.Proofs.Walk.WalkMeasurable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The record of the walk

The query set of the record of a walk, the mass at the start as a function of the record, the
agreement of the second array away from the queries, and the reduction of the first factor to
expectations over the walk. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {Ξ : Type} [MeasurableSpace Ξ]

/-- The cells that a walk with these lifetimes reads. -/
def readCells (r : ℕ) (y : Contact d n)
    (L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) : Finset (Fin d → ℤ) :=
  (WalkPath.positions y L.flatten).toFinset.biUnion fun v => latticeBox r v.1

theorem latticeBox_subset_readCells {k r : ℕ} (hk : k ≤ r) (y : Contact d n)
    (L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) :
    latticeBox k y.1 ⊆ readCells r y L := fun _ hz => by
  refine Finset.mem_biUnion.2 ⟨y, List.mem_toFinset.2 (by simp [WalkPath.positions]), ?_⟩
  exact latticeBox_subset_latticeBox (k := k) (k' := r) (m := 0) (self_mem_latticeBox 0 y.1)
    (by simpa using hk) hz

/-- The cells that lie within `m` of a read cell lie within `m + r` of the range. -/
theorem biUnion_readCells_subset (m r KN : ℕ) (h : m + r ≤ KN) (y : Contact d n)
    (L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))) :
    (readCells r y L).biUnion (latticeBox m) ⊆ rangeNbhd KN y L.flatten := fun j hj => by
  obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.1 hj
  obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.1 hi
  refine Finset.mem_biUnion.2 ⟨v.1, mem_visitedFinset.2 ⟨v, List.mem_toFinset.1 hv, rfl⟩, ?_⟩
  exact latticeBox_subset_latticeBox hiv h hji

/-- The procedure stops and its query set is the set of the cells that the path reads. -/
def IsReadRecord (r : ℕ) (y : Contact d n) (P : Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n))))
    (p : Ξ × Sample d S) : Prop :=
  P.Stops p.1 p.2 ∧ queriedFinset (P.recordMap p) = readCells r y (path (P.recordMap p))

theorem ae_isReadRecord {r : ℕ} {y : Contact d n} {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    {W : Sample d S → KilledWalk (Fin d → ℤ) (Contact d n)} {ρ : ℕ → ℝ≥0∞}
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Measure (Sample d S)} [IsProbabilityMeasure Q]
    (hrec : RecordsWalk ν W (fun v => latticeBox r v.1) ρ y P path)
    (hw : Measurable P.recordMap)
    (hstops : MeasurableSet {p : Ξ × Sample d S | P.Stops p.1 p.2})
    (hadm : ∀ᵐ x ∂Q, (W x).IsAdmissible) :
    ∀ᵐ p ∂ν.prod Q, IsReadRecord r y P path p := by
  have hpathm : ∀ L, MeasurableSet {p : Ξ × Sample d S | path (P.recordMap p) = L} :=
    fun L => hw (hrec.measurable_path L)
  have hm : MeasurableSet {p | IsReadRecord r y P path p} := by
    have h2 : {p : Ξ × Sample d S |
        queriedFinset (P.recordMap p) = readCells r y (path (P.recordMap p))} =
        ⋃ L, {p | path (P.recordMap p) = L} ∩
          P.recordMap ⁻¹' {w | queriedFinset w = readCells r y L} := by
      ext p
      simp
    have h1 : MeasurableSet {p : Ξ × Sample d S |
        queriedFinset (P.recordMap p) = readCells r y (path (P.recordMap p))} := by
      rw [h2]
      exact MeasurableSet.iUnion fun L => (hpathm L).inter
        (hw (measurableSet_queriedFinset_eq _))
    exact hstops.inter h1
  have h1 : ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν, IsReadRecord r y P path (ξ, x) := by
    filter_upwards [hadm] with x hx
    filter_upwards [hrec.queried x hx] with ξ hξ
    refine ⟨hξ.1, ?_⟩
    apply Finset.coe_injective
    have h3 : (↑(queriedFinset (P.record ξ x)) : Set (Fin d → ℤ)) = (P.record ξ x).queried := by
      ext i
      exact mem_queriedFinset
    change (↑(queriedFinset (P.record ξ x)) : Set (Fin d → ℤ)) =
      ↑(readCells r y (path (P.record ξ x)))
    rw [h3, hξ.2, readCells]
    simp
  have h4 : ∀ᵐ w ∂Q.prod ν, IsReadRecord r y P path w.swap :=
    (Measure.ae_prod_iff_ae_ae (measurable_swap hm)).2 h1
  have h5 := (Measure.measurePreserving_swap (μ := ν) (ν := Q)).quasiMeasurePreserving.ae h4
  simpa using h5

/-- The mass at the start is a function of the record. -/
theorem mass_recordArray {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) {r : ℕ} (hr : s.k ≤ r) {y : Contact d n}
    {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))} (a0 : S) (p : Ξ × Sample d S)
    (h : IsReadRecord r y P path p)
    (hread : ∀ e ∈ Set.range (P.record p.1 p.2).2.2, e.2 = p.2 e.1) :
    E.mass (recordArray a0 (P.recordMap p)) y = E.mass p.2 y := by
  refine hE.mass_local _ _ y fun z hz => ?_
  have hzq : z ∈ queriedFinset (P.recordMap p) := by
    rw [h.2]
    exact latticeBox_subset_readCells hr y _ hz
  exact recordArray_eq a0 _ p.2 hread (mem_queriedFinset.1 hzq)

/-- Almost surely the second array agrees with the first one away from the queried cells. -/
theorem ae_agree_compProd [StandardBorelSpace S] {μ : Measure (Ξ × Sample d S)} [SFinite μ]
    {κ : Kernel (Ξ × Sample d S) (Sample d S)} [IsMarkovKernel κ]
    {P : Procedure Ξ fun _ : Fin d → ℤ => S} (hw : Measurable P.recordMap)
    (h : ∀ p, ∀ᵐ x' ∂κ p, ∀ i, (∀ j ∈ (P.recordMap p).queried, ¬ latticeNear d 2 i j) →
      x' i = p.2 i) :
    ∀ᵐ rr ∂(μ ⊗ₘ κ), ∀ i,
      (∀ j ∈ (P.recordMap rr.1).queried, ¬ latticeNear d 2 i j) → rr.2 i = rr.1.2 i := by
  refine Measure.ae_compProd_of_ae_ae ?_ (Filter.Eventually.of_forall h)
  have h1 : {rr : (Ξ × Sample d S) × Sample d S | ∀ i,
      (∀ j ∈ (P.recordMap rr.1).queried, ¬ latticeNear d 2 i j) → rr.2 i = rr.1.2 i} =
      ⋂ i, (⋃ j, {rr | j ∈ (P.recordMap rr.1).queried} ∩ {_rr | latticeNear d 2 i j}) ∪
        {rr | rr.2 i = rr.1.2 i} := by
    ext rr
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff]
    refine forall_congr' fun i => ?_
    constructor
    · intro h
      by_cases h' : ∃ j, j ∈ (P.recordMap rr.1).queried ∧ latticeNear d 2 i j
      · exact Or.inl h'
      · exact Or.inr (h fun j hj hn => h' ⟨j, hj, hn⟩)
    · rintro (⟨j, hj, hn⟩ | h) h'
      · exact absurd hn (h' j hj)
      · exact h
  rw [h1]
  refine MeasurableSet.iInter fun i => (MeasurableSet.iUnion fun j => ?_).union ?_
  · exact ((hw.comp measurable_fst) (measurableSet_mem_queried j)).inter (MeasurableSet.const _)
  · exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))

/-- A function of the range of the recorded path, integrated over seed and array with a weight
that depends on the array, is the integral of the expectation over the walk. -/
theorem lintegral_mul_path {r q : ℕ} {y : Contact d n}
    {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    {W : Sample d S → KilledWalk (Fin d → ℤ) (Contact d n)}
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Measure (Sample d S)} [SFinite Q]
    (hrec : RecordsWalk ν W (fun v => latticeBox r v.1) (Pi.single q 1) y P path)
    (hw : Measurable P.recordMap) (hadm : ∀ᵐ x ∂Q, (W x).IsAdmissible)
    {g : Sample d S → ℝ≥0∞} (hg : Measurable g) (hgtop : ∀ x, g x ≠ ∞)
    {Φ : Sample d S → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞}
    (hΦ : ∀ l, Measurable fun x => Φ x l) :
    AEMeasurable (fun p => g p.2 * Φ p.2 (path (P.recordMap p)).flatten) (ν.prod Q) ∧
      ∫⁻ p, g p.2 * Φ p.2 (path (P.recordMap p)).flatten ∂ν.prod Q =
        ∫⁻ x, g x * (W x).lexpectLifetimes q y (Φ x) ∂Q := by
  classical
  have hpathm : ∀ L, MeasurableSet {p : Ξ × Sample d S | path (P.recordMap p) = L} :=
    fun L => hw (hrec.measurable_path L)
  set Psi : Ξ × Sample d S → ℝ≥0∞ := fun pp =>
    ∑' Ls, {pp' | path (P.recordMap pp') = Ls}.indicator (fun pp' => Φ pp'.2 Ls.flatten) pp
    with hPsi
  have hPsim : Measurable Psi := Measurable.tsum fun Ls =>
    ((hΦ _).comp measurable_snd).indicator (hpathm Ls)
  have hPsieq : ∀ pp, Psi pp = Φ pp.2 (path (P.recordMap pp)).flatten := by
    intro pp
    have h2 : ∀ Ls, Ls ≠ path (P.recordMap pp) →
        {pp' | path (P.recordMap pp') = Ls}.indicator
          (fun pp' => Φ pp'.2 Ls.flatten) pp = 0 := fun Ls hLs =>
      Set.indicator_of_notMem (s := {pp' | path (P.recordMap pp') = Ls}) (a := pp)
        (fun e => hLs (Eq.symm e)) _
    change ∑' Ls, _ = _
    rw [tsum_eq_single _ h2]
    exact Set.indicator_of_mem (s := {pp' | path (P.recordMap pp') = path (P.recordMap pp)})
      (a := pp) rfl fun pp' => Φ pp'.2 (path (P.recordMap pp)).flatten
  have hm : Measurable fun p : Ξ × Sample d S => g p.2 * Psi p :=
    (hg.comp measurable_snd).mul hPsim
  simp only [← hPsieq]
  refine ⟨hm.aemeasurable, ?_⟩
  rw [lintegral_prod_symm (fun p : Ξ × Sample d S => g p.2 * Psi p) hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hadm] with x hx
  rw [lintegral_const_mul' _ _ (hgtop x)]
  refine congrArg _ ?_
  rw [lintegral_congr fun ξ => hPsieq (ξ, x)]
  exact lintegral_path_record hrec x hx
    (fun Ls => measurable_prodMk_right (hpathm Ls)) (Φ x)

end HDHC.W8
