module

public import HDHC.Statements.Walk.RecordCondIndep
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.RecordLocality.Fill
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Proof of `RecordCondIndep`

For the queries `s` the conditional law of the block `j` given the values at `s` in the block is
explicit; on the event that the queries are `s`, the conditional law of the array given the record
is the product of these laws over finitely many blocks.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace RecordW1

variable {I J : Type*} [Countable I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  [∀ i, StandardBorelSpace (S i)] (b : I → J) (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q]

/-- The indices of `s` in the block `j`. -/
private abbrev blockPart (s : Set I) (j : J) : Set I := {i | i ∈ s ∧ b i = j}

omit [Countable I] [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)] in
private theorem nonempty_block [Nonempty (∀ i, S i)] (j : J) :
    Nonempty (∀ i : (b ⁻¹' {j} : Set I), S i) :=
  ‹Nonempty (∀ i, S i)›.map (restrictTo _)

/-- The conditional law of the block `j` given its values at the indices of `s`. -/
private noncomputable def blockKernel [Nonempty (∀ i, S i)] (s : Set I) (j : J) :
    Kernel (∀ i : blockPart b s j, S i) (∀ i : (b ⁻¹' {j} : Set I), S i) :=
  have := nonempty_block (S := S) b j
  condDistrib (restrictTo (b ⁻¹' {j})) (restrictTo (blockPart b s j)) Q

private theorem setLIntegral_blockKernel [Nonempty (∀ i, S i)] (s : Set I) (j : J)
    {H : Set (∀ i : blockPart b s j, S i)} (hH : MeasurableSet H)
    {U : Set (∀ i : (b ⁻¹' {j} : Set I), S i)} (hU : MeasurableSet U) :
    ∫⁻ x in restrictTo (blockPart b s j) ⁻¹' H,
        blockKernel b Q s j (restrictTo (blockPart b s j) x) U ∂Q =
      Q (restrictTo (blockPart b s j) ⁻¹' H ∩ restrictTo (b ⁻¹' {j}) ⁻¹' U) := by
  have := nonempty_block (S := S) b j
  have hY := measurable_restrictTo (S := S) (blockPart b s j)
  have hX := measurable_restrictTo (S := S) (b ⁻¹' {j})
  have : IsMarkovKernel (blockKernel b Q s j) :=
    inferInstanceAs (IsMarkovKernel (condDistrib _ _ _))
  have h : (Q.map (restrictTo (blockPart b s j))) ⊗ₘ blockKernel b Q s j =
      Q.map fun x => (restrictTo (blockPart b s j) x, restrictTo (b ⁻¹' {j}) x) :=
    compProd_map_condDistrib hY.aemeasurable hX.aemeasurable
  have h2 := congrArg (fun m => m (H ×ˢ U)) h
  rw [Measure.compProd_apply_prod hH hU, setLIntegral_map hH
    (Kernel.measurable_coe _ hU) hY, Measure.map_apply (hY.prodMk hX) (hH.prod hU)] at h2
  exact h2

/-- On an event that depends on the queried values only, the probability of a product event over
finitely many blocks is the integral of the product of the conditional probabilities. -/
private theorem measure_inter_blocks [Nonempty (∀ i, S i)]
    (hblocks : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) {s : Set I}
    (hs : s.Finite) (T : Finset J) (U : ∀ j, Set (∀ i : (b ⁻¹' {j} : Set I), S i))
    (hU : ∀ j, MeasurableSet (U j)) {G : Set (∀ i : s, S i)} (hG : MeasurableSet G) :
    Q (restrictTo s ⁻¹' G ∩ ⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j) =
      ∫⁻ x in restrictTo s ⁻¹' G,
        ∏ j ∈ T, blockKernel b Q s j (restrictTo (blockPart b s j) x) (U j) ∂Q := by
  classical
  -- the blocks that matter
  set M : Finset J := T ∪ hs.toFinset.image b with hM
  have hbM : ∀ i ∈ s, b i ∈ M := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (hs.mem_toFinset.2 hi))
  have hTM : T ⊆ M := Finset.subset_union_left
  let V : (∀ i, S i) → ∀ j : M, ∀ i : blockPart b s j, S i := fun x j => restrictTo _ x
  have hV : Measurable V := Measurable.of_eval fun j => measurable_restrictTo _
  have hmk : ∀ j : J, Measurable
      fun x => blockKernel b Q s j (restrictTo (blockPart b s j) x) (U j) := fun j =>
    (Kernel.measurable_coe (blockKernel b Q s j) (hU j)).comp (measurable_restrictTo _)
  set F : (∀ i, S i) → ℝ≥0∞ := fun x =>
    ∏ j ∈ T, blockKernel b Q s j (restrictTo (blockPart b s j) x) (U j) with hF
  have hFm : Measurable F := Finset.measurable_prod _ fun j _ => hmk j
  set E : Set (∀ i, S i) := ⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j with hE
  have hEm : MeasurableSet E :=
    Finset.measurableSet_biInter _ fun j _ => measurable_restrictTo _ (hU j)
  have key : (Q.restrict E).map V = (Q.withDensity F).map V := by
    have hrect : ∀ H : ∀ j : M, Set (∀ i : blockPart b s j, S i), (∀ j, MeasurableSet (H j)) →
        (Q.restrict E).map V (Set.univ.pi H) = (Q.withDensity F).map V (Set.univ.pi H) := by
      intro H hH
      have hHm : MeasurableSet (Set.univ.pi H) := MeasurableSet.univ_pi hH
      rw [Measure.map_apply hV hHm, Measure.map_apply hV hHm,
        Measure.restrict_apply (hV hHm), withDensity_apply _ (hV hHm)]
      -- the same sets for all blocks
      let H' : ∀ j : J, Set (∀ i : blockPart b s j, S i) := fun j =>
        if h : j ∈ M then H ⟨j, h⟩ else Set.univ
      have hH' : ∀ j, MeasurableSet (H' j) := fun j => by
        by_cases h : j ∈ M
        · simp only [H', h, dite_true]
          exact hH _
        · simp only [H', h, dite_false]
          exact MeasurableSet.univ
      let sel : ∀ j : J, (∀ i : (b ⁻¹' {j} : Set I), S i) → ∀ i : blockPart b s j, S i :=
        fun j y i => y ⟨i, i.2.2⟩
      have hsel : ∀ j, Measurable (sel j) := fun j =>
        Measurable.of_eval fun i => measurable_pi_apply _
      let C : ∀ j : J, Set (∀ i : (b ⁻¹' {j} : Set I), S i) := fun j =>
        sel j ⁻¹' H' j ∩ if j ∈ T then U j else Set.univ
      have hC : ∀ j, MeasurableSet (C j) := fun j =>
        (hsel j (hH' j)).inter (by split_ifs; exacts [hU j, MeasurableSet.univ])
      have hVH : V ⁻¹' Set.univ.pi H = ⋂ j ∈ M, restrictTo (blockPart b s j) ⁻¹' H' j := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
        refine ⟨fun h j hj => ?_, fun h j => ?_⟩
        · simp only [H', hj, dite_true]
          exact h ⟨j, hj⟩
        · have := h j j.2
          simpa only [H', j.2, dite_true] using this
      have hL : V ⁻¹' Set.univ.pi H ∩ E = ⋂ j ∈ M, restrictTo (b ⁻¹' {j}) ⁻¹' C j := by
        rw [hVH]
        ext x
        simp only [hE, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, C]
        refine ⟨fun h j hj => ⟨h.1 j hj, ?_⟩,
          fun h => ⟨fun j hj => (h j hj).1, fun j hj => ?_⟩⟩
        · split_ifs with hjT
          exacts [h.2 j hjT, Set.mem_univ _]
        · have := (h j (hTM hj)).2
          simpa only [hj, ite_true] using this
      let X : J → (∀ i : I, S i) → ℝ≥0∞ := fun j x =>
        (restrictTo (blockPart b s j) ⁻¹' H' j).indicator
          (fun x => if j ∈ T then
            blockKernel b Q s j (restrictTo (blockPart b s j) x) (U j) else 1) x
      let Y : ∀ j : J, (∀ i : (b ⁻¹' {j} : Set I), S i) → ℝ≥0∞ := fun j =>
        (sel j ⁻¹' H' j).indicator
          (fun y => if j ∈ T then blockKernel b Q s j (sel j y) (U j) else 1)
      have hY : ∀ j, Measurable (Y j) := fun j => by
        refine Measurable.indicator ?_ (hsel j (hH' j))
        split_ifs
        exacts [(Kernel.measurable_coe (blockKernel b Q s j) (hU j)).comp (hsel j),
          measurable_const]
      have hXY : ∀ j, X j = Y j ∘ restrictTo (b ⁻¹' {j}) := fun j => rfl
      have hXm : ∀ j, Measurable (X j) := fun j => by
        rw [hXY]
        exact (hY j).comp (measurable_restrictTo _)
      have hXi : iIndepFun X Q := by
        have := hblocks.comp Y hY
        simpa only [← hXY] using this
      have hR : (V ⁻¹' Set.univ.pi H).indicator F = fun x => ∏ j ∈ M, X j x := by
        funext x
        by_cases hx : x ∈ V ⁻¹' Set.univ.pi H
        · rw [Set.indicator_of_mem hx]
          rw [hVH, Set.mem_iInter₂] at hx
          have : ∀ j ∈ M, X j x = if j ∈ T then
              blockKernel b Q s j (restrictTo (blockPart b s j) x) (U j) else 1 := fun j hj =>
            Set.indicator_of_mem (hx j hj) _
          rw [Finset.prod_congr rfl this, Finset.prod_ite_mem, Finset.inter_eq_right.2 hTM]
        · rw [Set.indicator_of_notMem hx]
          rw [hVH, Set.mem_iInter₂] at hx
          push Not at hx
          obtain ⟨j, hj, hxj⟩ := hx
          exact (Finset.prod_eq_zero hj (Set.indicator_of_notMem hxj _)).symm
      have hfac : ∀ j ∈ M, ∫⁻ x, X j x ∂Q = Q (restrictTo (b ⁻¹' {j}) ⁻¹' C j) := by
        intro j _
        have hm : MeasurableSet (restrictTo (blockPart b s j) ⁻¹' H' j) :=
          measurable_restrictTo _ (hH' j)
        have hsplit : restrictTo (b ⁻¹' {j}) ⁻¹' C j =
            restrictTo (blockPart b s j) ⁻¹' H' j ∩
              restrictTo (b ⁻¹' {j}) ⁻¹' if j ∈ T then U j else Set.univ := rfl
        rw [lintegral_indicator hm, hsplit]
        split_ifs
        · exact setLIntegral_blockKernel b Q s j (hH' j) (hU j)
        · rw [setLIntegral_one, Set.preimage_univ, Set.inter_univ]
      rw [hL, ← lintegral_indicator (hV hHm), hR,
        lintegral_prod_eq_prod_lintegral_of_indepFun M X hXi hXm, Finset.prod_congr rfl hfac]
      exact hblocks.measure_inter_preimage_eq_mul M fun j _ => hC j
    have : IsFiniteMeasure ((Q.restrict E).map V) := inferInstance
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro - ⟨H, hH, rfl⟩
      exact hrect H fun j => hH j (Set.mem_univ _)
    · rw [← Set.pi_univ Set.univ]
      exact hrect _ fun _ => MeasurableSet.univ
  -- the event on the queried values
  let recon : (∀ j : M, ∀ i : blockPart b s j, S i) → ∀ i : s, S i := fun v i =>
    v ⟨b i, hbM i i.2⟩ ⟨i, i.2, rfl⟩
  have hrecon : Measurable recon := Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hGV : restrictTo s ⁻¹' G = V ⁻¹' (recon ⁻¹' G) := rfl
  have h := congrArg (fun m => m (recon ⁻¹' G)) key
  rw [Measure.map_apply hV (hrecon hG), Measure.map_apply hV (hrecon hG),
    Measure.restrict_apply (hV (hrecon hG)), withDensity_apply _ (hV (hrecon hG))] at h
  exact h

end RecordW1

open RecordW1

theorem RecordCondIndep.proof : RecordCondIndep.Stmt := by
  intro I J Ξ _ _ _ _ S _ _ b ν _ Q _ hblocks P hstop hm
  classical
  have hne : Nonempty (∀ i, S i) := nonempty_of_isProbabilityMeasure Q
  obtain ⟨x₀⟩ := hne
  have : Nonempty (∀ i, S i) := ⟨x₀⟩
  set μ : Measure (Ξ × ∀ i, S i) := ν.prod Q with hμ
  set W := P.recordMap with hW
  set η : Kernel (Record Ξ S) (∀ i, S i) := condDistrib (fun p => p.2) W μ with hη
  have hηm : IsMarkovKernel η := inferInstanceAs (IsMarkovKernel (condDistrib _ _ _))
  have hdis : (μ.map W) ⊗ₘ η = μ.map fun p => (W p, p.2) :=
    compProd_map_condDistrib hm.aemeasurable measurable_snd.aemeasurable
  have hR : ∀ j, Measurable (restrictTo (S := S) (b ⁻¹' {j})) := fun j => measurable_restrictTo _
  -- the product rule for one finite set of blocks and one choice of sets
  have prodRule : ∀ (T : Finset J) (U : ∀ j, Set (∀ i : (b ⁻¹' {j} : Set I), S i)),
      (∀ j, MeasurableSet (U j)) → ∀ᵐ w ∂μ.map W,
        η w (⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j) =
          ∏ j ∈ T, η w (restrictTo (b ⁻¹' {j}) ⁻¹' U j) := by
    intro T U hU
    let H : Finset I → Finset J → Record Ξ S → ℝ≥0∞ := fun s T w =>
      ∏ j ∈ T, blockKernel b Q s j (restrictTo (blockPart b (↑s) j) (fill x₀ w)) (U j)
    have hH : ∀ s T, Measurable (H s T) := fun s T => Finset.measurable_prod _ fun j _ =>
      (Kernel.measurable_coe (blockKernel b Q s j) (hU j)).comp
        ((measurable_restrictTo _).comp (measurable_fill x₀))
    have explicit : ∀ (s : Finset I) (T : Finset J), ∀ᵐ w ∂μ.map W, w.queried = ↑s →
        η w (⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j) = H s T w := by
      intro s T
      set E : Set (∀ i, S i) := ⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j with hE
      have hEm : MeasurableSet E :=
        Finset.measurableSet_biInter _ fun j _ => hR j (hU j)
      set Cs : Set (Record Ξ S) := {w | w.queried = ↑s} with hCs
      have hCm : MeasurableSet Cs := measurableSet_queried_eq _
      refine (ae_restrict_iff' hCm).1 ?_
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe η hEm)
        (hH s T) fun D hD _ => ?_
      rw [Measure.restrict_restrict hD]
      have hDC : MeasurableSet (D ∩ Cs) := hD.inter hCm
      obtain ⟨B, g, hB, hg, hBg⟩ :=
        (RecordLocality.proof I Ξ S P).2.2.2.2 (↑s) s.finite_toSet
      have hq : Measurable fun p : Ξ × ∀ i, S i => (p.1, restrictTo (s : Set I) p.2) :=
        measurable_fst.prodMk ((measurable_restrictTo _).comp measurable_snd)
      set A : Set (Ξ × ∀ i, S i) :=
        {p | (p.1, restrictTo (s : Set I) p.2) ∈ B ∧
          g (p.1, restrictTo (s : Set I) p.2) ∈ D} with hA
      have hAm : MeasurableSet A := (hq hB).inter ((hg.comp hq) hD)
      have hAW : (W ⁻¹' (D ∩ Cs) : Set _) =ᵐ[μ] A := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [hstop] with p hp
        have h1 := (hBg p.1 p.2).1
        have h2 := (hBg p.1 p.2).2
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hmem := h1.1 ⟨hp, h.2⟩
          refine ⟨hmem, ?_⟩
          rw [← h2 hmem]
          exact h.1
        · have hrec := h2 h.1
          refine ⟨?_, (h1.2 h.1).2⟩
          change P.record p.1 p.2 ∈ D
          rw [hrec]
          exact h.2
      have hL : ∫⁻ w in D ∩ Cs, η w E ∂μ.map W = μ (A ∩ Prod.snd ⁻¹' E) := by
        rw [← Measure.compProd_apply_prod hDC hEm, hdis,
          Measure.map_apply (hm.prodMk measurable_snd) (hDC.prod hEm)]
        exact measure_congr (hAW.inter (Filter.EventuallyEq.refl _ _))
      have hR' : ∫⁻ w in D ∩ Cs, H s T w ∂μ.map W = ∫⁻ p in A,
          ∏ j ∈ T, blockKernel b Q s j (restrictTo (blockPart b (↑s) j) p.2) (U j) ∂μ := by
        rw [setLIntegral_map hDC (hH s T) hm, setLIntegral_congr hAW]
        refine setLIntegral_congr_fun hAm fun p hp => ?_
        have hrec := (hBg p.1 p.2).2 hp.1
        have hqu : (P.record p.1 p.2).queried = ↑s := ((hBg p.1 p.2).1.2 hp.1).2
        refine Finset.prod_congr rfl fun j _ => ?_
        have : restrictTo (blockPart b (↑s) j) (fill x₀ (W p)) =
            restrictTo (blockPart b (↑s) j) p.2 :=
          funext fun i => fill_record P x₀ p.2 p.1 (hqu.symm ▸ i.2.1)
        rw [this]
      rw [hL, hR']
      have hsec : ∀ ξ : Ξ, MeasurableSet
          {y : ∀ i : (s : Set I), S i | (ξ, y) ∈ B ∧ g (ξ, y) ∈ D} := fun ξ =>
        measurable_prodMk_left (hB.inter (hg hD))
      have hprod : Measurable fun p : Ξ × ∀ i, S i =>
          ∏ j ∈ T, blockKernel b Q s j (restrictTo (blockPart b (↑s) j) p.2) (U j) :=
        Finset.measurable_prod _ fun j _ => (Kernel.measurable_coe
          (blockKernel b Q s j) (hU j)).comp ((measurable_restrictTo _).comp measurable_snd)
      rw [hμ, Measure.prod_apply (hAm.inter (measurable_snd hEm)), ← lintegral_indicator hAm,
        lintegral_prod _ (hprod.indicator hAm).aemeasurable]
      refine lintegral_congr fun ξ => ?_
      refine (measure_inter_blocks b Q hblocks s.finite_toSet T U hU (hsec ξ)).trans ?_
      rw [← lintegral_indicator (measurable_restrictTo _ (hsec ξ))]
      exact lintegral_congr fun x => rfl
    have h1 : ∀ᵐ w ∂μ.map W, ∀ s : Finset I, w.queried = ↑s →
        η w (⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j) = H s T w :=
      ae_all_iff.2 fun s => explicit s T
    have h2 : ∀ᵐ w ∂μ.map W, ∀ j ∈ T, ∀ s : Finset I, w.queried = ↑s →
        η w (restrictTo (b ⁻¹' {j}) ⁻¹' U j) = H s {j} w := by
      refine (ae_ball_iff T.countable_toSet).2 fun j _ => ae_all_iff.2 fun s => ?_
      simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left] using explicit s {j}
    filter_upwards [h1, h2] with w hw1 hw2
    have hs : w.queried = ↑w.finite_queried.toFinset := (Set.Finite.coe_toFinset _).symm
    rw [hw1 _ hs]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hw2 j hj _ hs]
    exact (Finset.prod_singleton _ _).symm
  -- independence under the conditional law
  have indep : ∀ᵐ w ∂μ.map W,
      iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) (η w) := by
    let C : ∀ j : J, Set (Set (∀ i : (b ⁻¹' {j} : Set I), S i)) := fun j =>
      Set.sInter '' {F | F.Finite ∧ F ⊆ MeasurableSpace.countableGeneratingSet _}
    have hCc : ∀ j, (C j).Countable := fun j =>
      (Set.countable_ofPred_finite_subset
        (MeasurableSpace.countable_countableGeneratingSet)).image _
    have hCm : ∀ j, ∀ c ∈ C j, MeasurableSet c := by
      rintro j _ ⟨F, ⟨hF, hFG⟩, rfl⟩
      exact MeasurableSet.sInter hF.countable fun t ht =>
        MeasurableSpace.measurableSet_countableGeneratingSet (hFG ht)
    have hCpi : ∀ j, IsPiSystem (C j) := by
      rintro j _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩ -
      exact ⟨F ∪ F', ⟨hF.1.union hF'.1, Set.union_subset hF.2 hF'.2⟩, Set.sInter_union F F'⟩
    have hCgen : ∀ j, (inferInstance : MeasurableSpace (∀ i : (b ⁻¹' {j} : Set I), S i)) =
        MeasurableSpace.generateFrom (C j) := by
      intro j
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le (hCm j))
      conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet
        (α := ∀ i : (b ⁻¹' {j} : Set I), S i)]
      refine MeasurableSpace.generateFrom_mono fun t ht => ?_
      exact ⟨{t}, ⟨Set.finite_singleton _, Set.singleton_subset_iff.2 ht⟩, Set.sInter_singleton _⟩
    have hCu : ∀ j, Set.univ ∈ C j := fun j =>
      ⟨∅, ⟨Set.finite_empty, Set.empty_subset _⟩, Set.sInter_empty⟩
    have : ∀ j, Countable (C j) := fun j => (hCc j).to_subtype
    have hall : ∀ᵐ w ∂μ.map W, ∀ q : Σ T : Finset J, ∀ j : T, C j,
        η w (⋂ j ∈ q.1, restrictTo (b ⁻¹' {j}) ⁻¹'
            (if h : j ∈ q.1 then (q.2 ⟨j, h⟩ : Set _) else Set.univ)) =
          ∏ j ∈ q.1, η w (restrictTo (b ⁻¹' {j}) ⁻¹'
            (if h : j ∈ q.1 then (q.2 ⟨j, h⟩ : Set _) else Set.univ)) := by
      refine ae_all_iff.2 fun q => prodRule q.1 _ fun j => ?_
      split_ifs with h
      exacts [hCm j _ (q.2 ⟨j, h⟩).2, MeasurableSet.univ]
    filter_upwards [hall] with w hw
    refine iIndepSets.iIndep (fun j => (hR j).comap_le)
      (fun j => Set.preimage (restrictTo (b ⁻¹' {j})) '' C j) (fun j => ?_) (fun j => ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne'
      refine ⟨c ∩ c', hCpi j c hc c' hc' ?_, rfl⟩
      obtain ⟨y, hy⟩ := hne'
      exact ⟨restrictTo (b ⁻¹' {j}) y, hy⟩
    · exact (congrArg (MeasurableSpace.comap (restrictTo (b ⁻¹' {j}))) (hCgen j)).trans
        MeasurableSpace.comap_generateFrom
    · rw [iIndepSets_iff]
      intro T f hf
      choose c hc hcf using hf
      have h := hw ⟨T, fun j => ⟨c j j.2, hc j j.2⟩⟩
      have hf' : ∀ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹'
          (if h : j ∈ T then (c j h : Set _) else Set.univ) = f j := fun j hj => by
        rw [dite_eq_left hj]
        exact hcf j hj
      rw [Set.iInter₂_congr hf', Finset.prod_congr rfl fun j hj => by rw [hf' j hj]] at h
      exact h
  refine ⟨⟨η, hηm, hdis, indep⟩, ?_⟩
  -- conditional independence of the σ-fields
  refine (iCondIndep_iff _ _ _ (fun j => ((hR j).comp measurable_snd).comap_le) _).2
    fun T f hf => ?_
  have hf' : ∀ j, ∃ U : Set (∀ i : (b ⁻¹' {j} : Set I), S i), MeasurableSet U ∧
      (j ∈ T → f j = Prod.snd ⁻¹' (restrictTo (b ⁻¹' {j}) ⁻¹' U)) := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨U, hU, h⟩ := hf j hj
      exact ⟨U, hU, fun _ => h.symm⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hj⟩
  choose U hU hfU using hf'
  have hinter : ⋂ j ∈ T, f j = (Prod.snd : Ξ × (∀ i, S i) → _) ⁻¹'
      ⋂ j ∈ T, restrictTo (b ⁻¹' {j}) ⁻¹' U j := by
    rw [Set.preimage_iInter₂]
    exact Set.iInter₂_congr fun j hj => hfU j hj
  have hce : ∀ E : Set (∀ i, S i), MeasurableSet E →
      (fun p => (η (W p)).real E) =ᵐ[μ] μ⟦Prod.snd ⁻¹' E | MeasurableSpace.comap W inferInstance⟧ :=
    fun E hE => condDistrib_ae_eq_condExp hm measurable_snd hE
  have h1 := hce _ (Finset.measurableSet_biInter T fun j _ => hR j (hU j))
  have h2 : ∀ᵐ p ∂μ, ∀ j ∈ T, (η (W p)).real (restrictTo (b ⁻¹' {j}) ⁻¹' U j) =
      (μ⟦f j | MeasurableSpace.comap W inferInstance⟧) p := by
    refine (ae_ball_iff T.countable_toSet).2 fun j hj => ?_
    rw [hfU j hj]
    exact hce _ (hR j (hU j))
  have h3 := ae_of_ae_map hm.aemeasurable (prodRule T U hU)
  rw [hinter]
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  rw [← hp1, Finset.prod_apply, ← Finset.prod_congr rfl hp2]
  simp only [measureReal_def, hp3, ENNReal.toReal_prod]

end HDHC
