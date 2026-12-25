module

public import HDHC.Statements.Walk.RecordSimulation
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.RecordSimulation.Simulator

/-!
# Proof of `RecordSimulation`

The drawn values at a fixed sequence have the law of the array (`map_simVal`); summing over the
sequences at which the procedure stops gives the joint law of the blocks and the record. The
procedure on the blocks is `simulator`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

open RecordW1 SimW1

theorem RecordSimulation.proof : RecordSimulation.Stmt := by
  intro I J Ξ _ _ _ _ S _ _ near ν _ Q _ hsymm hQ B hB hfinB P hstop
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat J
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hB' : ∀ j j', j ≠ j' → ∀ i ∈ B j, ∀ i' ∈ B j', ¬near i i' := fun j j' h => (hB j j' h).2
  have hfin : ∀ s : Set I, s.Finite → (nearBlocks near B s).Finite := fun s hs => by
    refine (hs.biUnion fun i _ => hfinB i).subset fun j hj => ?_
    obtain ⟨i, hi, h⟩ := hj
    exact Set.mem_biUnion hi h
  have hY := measurable_blockData (S := S) B
  set y₀ := blockData B x₀ with hy₀
  set QY : Measure (∀ j, Block S B j) := Q.map (blockData B) with hQY
  set ν' : Measure (Seed Ξ) := ν.prod uniforms with hν'
  set P' := simulator near B Q P y₀ enc henc with hP'
  set g := simRecord near B Q P y₀ with hg
  have hgm : Measurable g := measurable_simRecord
  have hrec : Measurable P.recordMap := measurable_recordMap P
  have hrec' : Measurable P'.recordMap := measurable_recordMap P'
  -- the events that the queries are a given sequence
  set A : (Σ n, Fin n → I) → Set (Ξ × ∀ i, S i) := fun c =>
    {p | EndsSeq P c.2 p.1 fun k => p.2 (c.2 k)} with hA
  set E : (Σ n, Fin n → I) → Set (Seed Ξ × ∀ j, Block S B j) := fun c =>
    {p | Finishes near B Q P c.2 p.1 p.2} with hE
  have hv : ∀ c : Σ n, Fin n → I, Measurable fun p : Ξ × ∀ i, S i =>
      (p.1, fun k => p.2 (c.2 k)) := fun c =>
    measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply (c.2 k)).comp measurable_snd)
  have hAm : ∀ c, MeasurableSet (A c) := fun c => hv c (measurableSet_endsSeq P c.2)
  have hEm : ∀ c, MeasurableSet (E c) := fun c => measurableSet_finishes c.2
  have hAd : Pairwise (Function.onFun Disjoint A) := fun c c' hne =>
    Set.disjoint_left.2 fun p h h' => hne (by
      have e := (record_of_endsSeq h).symm.trans (record_of_endsSeq h')
      have e2 := congrArg (fun w : Record Ξ S => (⟨w.2.1, fun k => (w.2.2 k).1⟩ :
        Σ n, Fin n → I)) e
      exact e2)
  have hEd : Pairwise (Function.onFun Disjoint E) := fun c c' hne =>
    Set.disjoint_left.2 fun p h h' => hne (finishes_unique h h')
  -- transfer of integrals over these events
  have transfer : ∀ (c : Σ n, Fin n → I)
      (F : (∀ j, Block S B j) × Ξ × (∀ k, S (c.2 k)) → ℝ≥0∞), Measurable F →
      ∫⁻ p in E c, F (p.2, p.1.1, simVal near B Q c.1 c.2 (p.1.2, p.2)) ∂ν'.prod QY =
        ∫⁻ p in A c, F (blockData B p.2, p.1, fun k => p.2 (c.2 k)) ∂ν.prod Q := by
    intro c F hF
    set G : (∀ j, Block S B j) × Ξ × (∀ k, S (c.2 k)) → ℝ≥0∞ :=
      {q | EndsSeq P c.2 q.2.1 q.2.2}.indicator F with hG
    have hGm : Measurable G :=
      hF.indicator (measurable_snd (measurableSet_endsSeq P c.2))
    have hsim := measurable_simVal near B Q c.1 c.2
    have hz : Measurable fun x : ∀ i, S i => fun k => x (c.2 k) :=
      Measurable.of_eval fun k => measurable_pi_apply _
    have hl : Measurable fun p : Seed Ξ × (∀ j, Block S B j) =>
        (p.2, p.1.1, simVal near B Q c.1 c.2 (p.1.2, p.2)) :=
      measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
        (hsim.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hr : Measurable fun p : Ξ × ∀ i, S i =>
        (blockData B p.2, p.1, fun k => p.2 (c.2 k)) :=
      (hY.comp measurable_snd).prodMk (measurable_fst.prodMk (hz.comp measurable_snd))
    have hGl : Measurable fun p : Seed Ξ × (∀ j, Block S B j) =>
        G (p.2, p.1.1, simVal near B Q c.1 c.2 (p.1.2, p.2)) := hGm.comp hl
    have hGr : Measurable fun p : Ξ × ∀ i, S i =>
        G (blockData B p.2, p.1, fun k => p.2 (c.2 k)) := hGm.comp hr
    have h1 : ∫⁻ p in E c, F (p.2, p.1.1, simVal near B Q c.1 c.2 (p.1.2, p.2)) ∂ν'.prod QY =
        ∫⁻ p, G (p.2, p.1.1, simVal near B Q c.1 c.2 (p.1.2, p.2)) ∂ν'.prod QY := by
      rw [← lintegral_indicator (hEm c)]
      exact lintegral_congr fun p => rfl
    have h2 : ∫⁻ p in A c, F (blockData B p.2, p.1, fun k => p.2 (c.2 k)) ∂ν.prod Q =
        ∫⁻ p, G (blockData B p.2, p.1, fun k => p.2 (c.2 k)) ∂ν.prod Q := by
      rw [← lintegral_indicator (hAm c)]
      exact lintegral_congr fun p => rfl
    rw [h1, h2, lintegral_prod _ hGl.aemeasurable, lintegral_prod _ hGr.aemeasurable, hν',
      lintegral_prod _ hGl.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun ξ => ?_
    have hGξ : Measurable fun q : (∀ j, Block S B j) × (∀ k, S (c.2 k)) => G (q.1, ξ, q.2) :=
      hGm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hl' : Measurable fun ω : (ℕ → unitInterval) × (∀ j, Block S B j) =>
        (ω.2, simVal near B Q c.1 c.2 ω) := measurable_snd.prodMk hsim
    have hGl' : Measurable fun ω : (ℕ → unitInterval) × (∀ j, Block S B j) =>
        G (ω.2, ξ, simVal near B Q c.1 c.2 ω) := hGξ.comp hl'
    calc ∫⁻ l, ∫⁻ y, G (y, ξ, simVal near B Q c.1 c.2 (l, y)) ∂QY ∂uniforms
        = ∫⁻ ω, G (ω.2, ξ, simVal near B Q c.1 c.2 ω) ∂uniforms.prod QY :=
          (lintegral_prod _ hGl'.aemeasurable).symm
      _ = ∫⁻ x, G (blockData B x, ξ, fun k => x (c.2 k)) ∂Q := by
          rw [← lintegral_map (f := fun q => G (q.1, ξ, q.2)) hGξ hl', hQY,
            map_simVal near B Q hsymm hQ hB' c.1 c.2, lintegral_map hGξ (hY.prodMk hz)]
  -- both families of events exhaust the space
  have hAU : ∀ᵐ p ∂ν.prod Q, p ∈ ⋃ c, A c := by
    filter_upwards [hstop] with p hp
    obtain ⟨n, z, hz⟩ := (stops_iff_exists_endsSeq P p.1 p.2).1 hp
    exact Set.mem_iUnion.2 ⟨⟨n, z⟩, hz⟩
  have hmass : ∀ c, (ν'.prod QY) (E c) = (ν.prod Q) (A c) := fun c => by
    simpa only [setLIntegral_one] using transfer c (fun _ => 1) measurable_const
  have : IsProbabilityMeasure QY := inferInstanceAs (IsProbabilityMeasure (Q.map _))
  have hEU : ∀ᵐ p ∂ν'.prod QY, p ∈ ⋃ c, E c := by
    rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff (MeasurableSet.iUnion hEm),
      measure_iUnion hEd hEm, tsum_congr hmass, ← measure_iUnion hAd hAm,
      ← prob_compl_eq_zero_iff (MeasurableSet.iUnion hAm)]
    exact ae_iff.1 hAU
  have hrun : ∀ (c : Σ n, Fin n → I), ∀ p ∈ E c,
      g (P'.recordMap p) = (p.1.1, ⟨c.1, readSeq c.2 (simVal near B Q c.1 c.2 (p.1.2, p.2))⟩) :=
    fun c p hp => simRecord_record henc hp (hfin _ (Set.finite_range _))
  have hstop' : P'.StopsAE ν' QY := by
    filter_upwards [hEU] with p hp
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hp
    exact simulator_stops henc hc (hfin _ (Set.finite_range _))
  -- the joint law
  have hlaw : ((ν'.prod QY).map fun p => (p.2, g (P'.recordMap p))) =
      (ν.prod Q).map fun p => (blockData B p.2, P.recordMap p) := by
    have hl : Measurable fun p : Seed Ξ × (∀ j, Block S B j) => (p.2, g (P'.recordMap p)) :=
      measurable_snd.prodMk (hgm.comp hrec')
    have hr : Measurable fun p : Ξ × ∀ i, S i => (blockData B p.2, P.recordMap p) :=
      (hY.comp measurable_snd).prodMk hrec
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hFl : Measurable fun p : Seed Ξ × (∀ j, Block S B j) =>
        F (p.2, g (P'.recordMap p)) := hF.comp hl
    have hFr : Measurable fun p : Ξ × ∀ i, S i => F (blockData B p.2, P.recordMap p) :=
      hF.comp hr
    rw [lintegral_map hF hl, lintegral_map hF hr,
      ← setLIntegral_univ (μ := ν'.prod QY), ← setLIntegral_univ (μ := ν.prod Q)]
    have hsE : (⋃ c, E c : Set _) =ᵐ[ν'.prod QY] Set.univ := Filter.eventuallyEqSet_univ.2 hEU
    have hsA : (⋃ c, A c : Set _) =ᵐ[ν.prod Q] Set.univ := Filter.eventuallyEqSet_univ.2 hAU
    rw [← setLIntegral_congr hsE, ← setLIntegral_congr hsA, lintegral_iUnion hEm hEd,
      lintegral_iUnion hAm hAd]
    refine tsum_congr fun c => ?_
    have hF' : Measurable fun q : (∀ j, Block S B j) × Ξ × (∀ k, S (c.2 k)) =>
        F (q.1, (q.2.1, ⟨c.1, readSeq c.2 q.2.2⟩)) :=
      hF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_sigmaMk c.1).comp ((measurable_readSeq c.2).comp
          (measurable_snd.comp measurable_snd)))))
    refine (setLIntegral_congr_fun (hEm c) fun p hp => ?_).trans
      ((transfer c _ hF').trans (setLIntegral_congr_fun (hAm c) fun p hp => ?_))
    · simp only [hrun c p hp]
    · exact congrArg (fun w => F (blockData B p.2, w)) (record_of_endsSeq hp).symm
  -- what is read
  have hprop : ∀ᵐ p ∂ν'.prod QY,
      (∀ j ∈ (P'.recordMap p).queried, ∃ i ∈ B j, ∃ i' ∈ (g (P'.recordMap p)).queried,
        near i i') ∧ Function.Injective fun k => ((P'.recordMap p).2.2 k).1 := by
    filter_upwards [hEU] with p hp
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hp
    obtain ⟨m, w, hw, hinj, hrange⟩ := simulator_record (y₀ := y₀) henc hc
      (hfin _ (Set.finite_range _))
    have hw' : P'.recordMap p = (p.1, ⟨m, readSeq w fun k => p.2 (w k)⟩) := hw
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj' : j ∈ nearBlocks near B (Set.range c.2) := by
        rw [hw'] at hj
        rw [← hrange]
        exact hj
      obtain ⟨i', ⟨k, rfl⟩, i, hi, hn⟩ := hj'
      refine ⟨i, hi, c.2 k, ?_, hn⟩
      rw [hrun c p hc]
      exact ⟨k, rfl⟩
    · rw [hw']
      exact hinj
  exact ⟨Seed Ξ, inferInstance, inferInstance, ν', inferInstance, P', g, hgm, hstop', hlaw,
    hprop.mono fun _ h => h.1, hprop.mono fun _ h => h.2⟩

end HDHC
