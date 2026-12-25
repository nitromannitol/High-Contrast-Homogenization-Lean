module

public import HDHC.Statements.Three.SeparatedInteriors
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.RecordSimulation
public import HDHC.Proofs.Walk.RecordLocality.Sequences
public import HDHC.Proofs.Three.SeparatedInteriors.Grid
public import HDHC.Proofs.Three.SeparatedInteriors.Projection

/-!
# Proof of `SeparatedInteriors`

The interiors are separated, so `RecordSimulation` applies to the blocks `B j`. The simulated record
with all blocks has the law of the original record with all blocks. This gives the two inequalities:
for the projections by the tower property, and for the query probabilities by integrating over the
events of the blocks.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace SeparatedInteriors

theorem prod_inter_preimage_snd {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    {B : Set (Θ × X)} (hB : MeasurableSet B) {t : Set X} (ht : MeasurableSet t) :
    (ν.prod Q) (B ∩ Prod.snd ⁻¹' t) = ∫⁻ x in t, ν {ξ | (ξ, x) ∈ B} ∂Q := by
  rw [Measure.prod_apply_symm (hB.inter (measurable_snd ht)), ← lintegral_indicator ht]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ t
  · simp only [Set.indicator_of_mem h]; congr 1; ext ξ; simp [h]
  · simp only [Set.indicator_of_notMem h]; convert measure_empty (μ := ν); ext ξ; simp [h]

/-- Let `(Y x, g W')` have the law of `(Y x, W)`, and let the event `W' ∈ A'` imply `g W' ∈ A`.
Then the probability of `W' ∈ A'` given `Y` is at most that of `W ∈ A`. -/
theorem ae_toReal_le_condExp {X T Θ Θ' R R' : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace Θ] [MeasurableSpace Θ'] [MeasurableSpace R] [MeasurableSpace R']
    {Q : Measure X} [IsProbabilityMeasure Q] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {ν' : Measure Θ'} [IsProbabilityMeasure ν'] {Y : X → T} (hY : Measurable Y)
    {W : Θ × X → R} (hW : Measurable W) {W' : Θ' × T → R'} (hW' : Measurable W')
    {g : R' → R} (hg : Measurable g)
    (hlaw : ((ν'.prod (Q.map Y)).map fun p => (p.2, g (W' p))) =
      ((ν.prod Q).map fun p => (Y p.2, W p)))
    {A : Set R} (hA : MeasurableSet A) {A' : Set R'} (hA' : MeasurableSet A')
    (hsub : ∀ᵐ p ∂ν'.prod (Q.map Y), W' p ∈ A' → g (W' p) ∈ A) :
    ∀ᵐ x ∂Q, (ν' {ξ | W' (ξ, Y x) ∈ A'}).toReal ≤
      (Q[fun x => (ν {ξ | W (ξ, x) ∈ A}).toReal | MeasurableSpace.comap Y inferInstance]) x := by
  have hprob : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  let φ : X → ℝ := fun x => (ν {ξ | W (ξ, x) ∈ A}).toReal
  let ψ : T → ℝ := fun y => (ν' {ξ | W' (ξ, y) ∈ A'}).toReal
  have q2 : Measurable fun x => ν {ξ | W (ξ, x) ∈ A} := measurable_measure_prodMk_right (hW hA)
  have q1' : Measurable fun y => ν' {ξ | W' (ξ, y) ∈ A'} :=
    measurable_measure_prodMk_right (hW' hA')
  have q1 : Measurable fun x => ν' {ξ | W' (ξ, Y x) ∈ A'} := q1'.comp hY
  have hφ : Measurable φ := q2.ennreal_toReal
  have hψ : Measurable ψ := q1'.ennreal_toReal
  have bφ : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have bψ : ∀ y, ‖ψ y‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have iφ : Integrable φ Q := Integrable.of_bound hφ.aestronglyMeasurable 1 (.of_forall bφ)
  have iψ : Integrable (fun x => ψ (Y x)) Q :=
    Integrable.of_bound (hψ.comp hY).aestronglyMeasurable 1 (.of_forall fun x => bψ _)
  have key : ∀ t, MeasurableSet t → ∫⁻ x in Y ⁻¹' t, ν' {ξ | W' (ξ, Y x) ∈ A'} ∂Q ≤
      ∫⁻ x in Y ⁻¹' t, ν {ξ | W (ξ, x) ∈ A} ∂Q := by
    intro t ht
    have f1 := prod_inter_preimage_snd ν' (Q.map Y) (hW' hA') ht
    have f2 := prod_inter_preimage_snd ν Q (hW hA) (hY ht)
    have f3 : ∫⁻ y in t, ν' {ξ | (ξ, y) ∈ W' ⁻¹' A'} ∂Q.map Y =
        ∫⁻ x in Y ⁻¹' t, ν' {ξ | W' (ξ, Y x) ∈ A'} ∂Q := setLIntegral_map ht q1' hY
    rw [← f3, ← f1]
    refine le_trans ?_ f2.le
    have f4 : (ν'.prod (Q.map Y)) ({p | g (W' p) ∈ A} ∩ Prod.snd ⁻¹' t) =
        (ν.prod Q) (W ⁻¹' A ∩ Prod.snd ⁻¹' (Y ⁻¹' t)) := by
      have m1 : Measurable fun p : Θ' × T => (p.2, g (W' p)) := measurable_snd.prodMk (hg.comp hW')
      have m2 : Measurable fun p : Θ × X => (Y p.2, W p) := (hY.comp measurable_snd).prodMk hW
      have h1 := Measure.map_apply (μ := ν'.prod (Q.map Y)) m1 (ht.prod hA)
      have h2 := Measure.map_apply (μ := ν.prod Q) m2 (ht.prod hA)
      have h3 := h1.symm.trans ((congrArg (fun m => m (t ×ˢ A)) hlaw).trans h2)
      have s1 : ({p | g (W' p) ∈ A} ∩ Prod.snd ⁻¹' t) =
          (fun p : Θ' × T => (p.2, g (W' p))) ⁻¹' (t ×ˢ A) := by
        ext p; exact and_comm
      have s2 : (W ⁻¹' A ∩ Prod.snd ⁻¹' (Y ⁻¹' t)) =
          (fun p : Θ × X => (Y p.2, W p)) ⁻¹' (t ×ˢ A) := by
        ext p; exact and_comm
      rw [s1, s2]; exact h3
    rw [← f4]
    refine measure_mono_ae ?_
    filter_upwards [hsub] with p hp hp2
    exact ⟨hp hp2.1, hp2.2⟩
  have fin1 : ∀ s, ∫⁻ x in s, ν {ξ | W (ξ, x) ∈ A} ∂Q ≠ ∞ := fun s =>
    ne_top_of_le_ne_top ENNReal.one_ne_top <| (setLIntegral_le_lintegral _ _).trans <|
      (lintegral_mono fun x => prob_le_one).trans (by simp)
  have key2 : ∀ t, MeasurableSet t → ∫ x in Y ⁻¹' t, ψ (Y x) ∂Q ≤ ∫ x in Y ⁻¹' t, φ x ∂Q := by
    intro t ht
    have r1 : ∫ x in Y ⁻¹' t, ψ (Y x) ∂Q = (∫⁻ x in Y ⁻¹' t, ν' {ξ | W' (ξ, Y x) ∈ A'} ∂Q).toReal :=
      integral_toReal q1.aemeasurable (.of_forall fun x => measure_lt_top _ _)
    have r2 : ∫ x in Y ⁻¹' t, φ x ∂Q = (∫⁻ x in Y ⁻¹' t, ν {ξ | W (ξ, x) ∈ A} ∂Q).toReal :=
      integral_toReal q2.aemeasurable (.of_forall fun x => measure_lt_top _ _)
    rw [r1, r2]
    exact ENNReal.toReal_mono (fin1 _) (key t ht)
  have hle := hY.comap_le
  have sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] fun x => ψ (Y x) :=
    (hψ.comp (comap_measurable Y)).stronglyMeasurable
  refine ae_le_of_ae_le_trim (hm := hle) ?_
  refine ae_le_of_forall_setIntegral_le (iψ.trim hle sm)
    (integrable_condExp.trim hle stronglyMeasurable_condExp) ?_
  rintro s ⟨t, ht, rfl⟩ -
  have r1 := setIntegral_trim (μ := Q) hle sm ⟨t, ht, rfl⟩
  have r2 := setIntegral_trim (μ := Q) hle (stronglyMeasurable_condExp (f := φ) (μ := Q))
    ⟨t, ht, rfl⟩
  have r3 := setIntegral_condExp (μ := Q) hle iφ ⟨t, ht, rfl⟩
  exact r1.symm.le.trans ((key2 t ht).trans (r3.symm.le.trans r2.le))

end SeparatedInteriors

open SeparatedInteriors RecordW1 in
theorem SeparatedInteriors.proof : SeparatedInteriors.Stmt := by
  intro d l b S Ξ _ _ _ _ ν _ Q _ _ hl hQ Y
  refine ⟨iIndepFun_restrictTo_gridInterior hl Q hQ, fun P hP => ?_⟩
  obtain ⟨Ξ', _, _, ν', _, P', g, hg, hst, hlaw, hq, -⟩ := RecordSimulation.proof
    (Fin d → ℤ) (Fin d → ℤ) Ξ (fun _ => S) (latticeNear d 2) ν Q
    ⟨fun a c h i => by rw [abs_sub_comm]; exact h i⟩ hQ (gridInterior l b)
    (fun j j' h => ⟨disjoint_gridInterior hl h, not_near_of_mem hl h⟩)
    (finite_near_gridInterior hl) P hP
  have hY : Measurable Y := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    measurable_pi_apply (i : Fin d → ℤ)
  have hprob : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hW := (RecordLocality.proof _ Ξ (fun _ : Fin d → ℤ => S) P).1
  have hW' := (RecordLocality.proof _ Ξ' (fun j : Fin d → ℤ => gridInterior l b j → S) P').1
  have hne : Nonempty S :=
    (nonempty_of_isProbabilityMeasure Q).map fun x => x 0
  refine ⟨Ξ', _, ‹_›, ν', ‹_›, P', hst, fun G hG hG2 => ?_, fun j => ?_⟩
  · have hG2' : MemLp (fun x => G (Y x)) 2 Q :=
      (memLp_map_measure_iff hG.aestronglyMeasurable hY.aemeasurable).1 hG2
    exact lintegral_condExp_sq_le_of_map_eq (ν.prod Q) (ν'.prod (Q.map Y)) (Y := fun p => Y p.2)
      (Y' := fun p => p.2) (hY.comp measurable_snd) measurable_snd hW hW' hg hlaw hG
      (hG2'.comp_measurePreserving measurePreserving_snd)
      (hG2.comp_measurePreserving measurePreserving_snd)
  · let A : Set (Record Ξ fun _ : Fin d → ℤ => S) :=
      {w | ∃ i ∈ gridInterior l b j, ∃ i' ∈ w.queried, latticeNear d 2 i i'}
    let A' : Set (Record Ξ' fun j : Fin d → ℤ => gridInterior l b j → S) := {w | j ∈ w.queried}
    have hA : MeasurableSet A := by
      have : A = ⋃ i ∈ gridInterior l b j, ⋃ i' ∈ {i' | latticeNear d 2 i i'},
          {w | i' ∈ w.queried} := by
        ext w
        simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        exact exists_congr fun i => and_congr_right fun _ => exists_congr fun i' => and_comm
      rw [this]
      exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
        MeasurableSet.biUnion (Set.to_countable _) fun i' _ => measurableSet_mem_queried i'
    exact ae_toReal_le_condExp hY hW hW' hg hlaw hA (A' := A') (measurableSet_mem_queried j)
      (hq.mono fun p hp h => hp j h)

end HDHC
