module

public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.FluxVariance.Records
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Projections on records of functions of the array

Helpers for `InteriorProjection.Stmt`. The seed is independent of the array. So for a function `G`
of the array the conditional expectation given the record of a procedure that queried the set `s` is
the conditional expectation of `G` given the coordinates in `s`: it does not depend on the
procedure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H7

variable {I S Ξ : Type} [MeasurableSpace S] [MeasurableSpace Ξ]

/-- The conditional expectation of `G` given the coordinates of the array in `s`. -/
noncomputable def coordProj (Q : Measure (I → S)) (G : (I → S) → ℝ) (s : Set I) :
    (I → S) → ℝ :=
  Q[G | MeasurableSpace.comap (restrictTo (S := fun _ => S) s) inferInstance]

theorem measurable_restrictTo' (s : Set I) :
    Measurable (restrictTo (S := fun _ : I => S) s) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : I)

theorem comap_restrictTo_le (s : Set I) :
    MeasurableSpace.comap (restrictTo (S := fun _ => S) s) inferInstance ≤
      (inferInstance : MeasurableSpace (I → S)) :=
  (measurable_restrictTo' s).comap_le

theorem measurable_coordProj (Q : Measure (I → S)) (G : (I → S) → ℝ) (s : Set I) :
    Measurable (coordProj Q G s) :=
  (stronglyMeasurable_condExp.mono (comap_restrictTo_le s)).measurable

/-- The projection depends only on the coordinates in `s`. -/
theorem coordProj_congr (Q : Measure (I → S)) (G : (I → S) → ℝ) {s : Set I} {x x' : I → S}
    (h : ∀ i ∈ s, x i = x' i) : coordProj Q G s x = coordProj Q G s x' := by
  have hm : Measurable[MeasurableSpace.comap (restrictTo (S := fun _ => S) s) inferInstance]
      (coordProj Q G s) := stronglyMeasurable_condExp.measurable
  obtain ⟨g, -, hg⟩ := hm.exists_eq_measurable_comp
  have h1 : restrictTo (S := fun _ => S) s x = restrictTo (S := fun _ => S) s x' :=
    funext fun i => h i i.2
  rw [hg]
  exact congrArg g h1

variable [Countable I] [DecidableEq I]

/-- The conditional expectation of a function of the array given the record. -/
theorem condExp_record {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Measure (I → S)}
    [IsProbabilityMeasure Q] (P : Procedure Ξ fun _ : I => S) (hP : P.StopsAE ν Q)
    {G : (I → S) → ℝ} (hG : Integrable G Q) :
    (ν.prod Q)[fun p => G p.2 | MeasurableSpace.comap P.recordMap inferInstance] =ᵐ[ν.prod Q]
      fun p => coordProj Q G (P.record p.1 p.2).queried p.2 := by
  classical
  have hRL := RecordLocality.proof I Ξ (fun _ => S) P
  obtain ⟨hPm, hstops, -, hentry, hfin⟩ := hRL
  have hne : Nonempty (I → S) := nonempty_of_isProbabilityMeasure Q
  obtain ⟨x0⟩ := hne
  have hle : MeasurableSpace.comap P.recordMap inferInstance ≤
      (inferInstance : MeasurableSpace (Ξ × (I → S))) := hPm.comap_le
  set Φ : Ξ × (I → S) → ℝ := fun p => coordProj Q G (P.record p.1 p.2).queried p.2 with hΦ
  -- the projection as a function of the record
  have hΦm : AEStronglyMeasurable[MeasurableSpace.comap P.recordMap inferInstance] Φ
      (ν.prod Q) := by
    rcases isEmpty_or_nonempty I with h | ⟨⟨i0⟩⟩
    · have : ∀ p : Ξ × (I → S), Φ p = coordProj Q G ∅ x0 := fun p => by
        have h1 : (P.record p.1 p.2).queried = ∅ := Set.eq_empty_of_isEmpty _
        have h2 : p.2 = x0 := funext fun i => (h.false i).elim
        change coordProj Q G (P.record p.1 p.2).queried p.2 = coordProj Q G ∅ x0
        rw [h1, h2]
      exact ⟨fun _ => coordProj Q G ∅ x0, stronglyMeasurable_const,
        Filter.Eventually.of_forall this⟩
    set a0 : S := x0 i0 with ha0
    set Ψ : Record Ξ (fun _ : I => S) → ℝ := fun w =>
      coordProj Q G (W8.queriedFinset w) (W8.recordArray a0 w) with hΨ
    have hΨm : Measurable Ψ :=
      W8.measurable_of_countable_cases (fun w => W8.queriedFinset w)
        (fun F => W8.measurableSet_queriedFinset_eq F)
        (fun F w => coordProj Q G (F : Set I) (W8.recordArray a0 w))
        fun F => (measurable_coordProj Q G _).comp (W8.measurable_recordArray a0)
    have h1 : Φ =ᵐ[ν.prod Q] fun p => Ψ (P.recordMap p) := by
      filter_upwards [hP] with p hp
      have hq : (W8.queriedFinset (P.recordMap p) : Set I) = (P.record p.1 p.2).queried := by
        ext i
        exact W8.mem_queriedFinset
      change coordProj Q G (P.record p.1 p.2).queried p.2 =
        coordProj Q G (W8.queriedFinset (P.recordMap p)) (W8.recordArray a0 (P.recordMap p))
      rw [hq]
      refine coordProj_congr Q G fun i hi => ?_
      exact (W8.recordArray_eq a0 (P.recordMap p) p.2 (hentry p.1 p.2) hi).symm
    exact ⟨fun p => Ψ (P.recordMap p),
      (hΨm.comp (comap_measurable P.recordMap)).stronglyMeasurable, h1⟩
  -- the pieces with a given query set
  set A : Finset I → Set (Ξ × (I → S)) := fun F =>
    {p | P.Stops p.1 p.2 ∧ (P.record p.1 p.2).queried = (F : Set I)} with hA
  have hrec : ∀ F : Finset I, ∀ B : Set (Record Ξ fun _ : I => S), MeasurableSet B →
      ∃ C : Set (Ξ × (∀ _i : (F : Set I), S)), MeasurableSet C ∧
        P.recordMap ⁻¹' B ∩ A F =
          (fun p => (p.1, restrictTo (S := fun _ => S) (F : Set I) p.2)) ⁻¹' C := by
    intro F B hB
    obtain ⟨C, g, hC, hg, h⟩ := hfin F F.finite_toSet
    refine ⟨C ∩ g ⁻¹' B, hC.inter (hg hB), ?_⟩
    ext p
    constructor
    · rintro ⟨hpB, hpA⟩
      have h1 := (h p.1 p.2).1.1 hpA
      refine ⟨h1, ?_⟩
      rw [Set.mem_preimage, ← (h p.1 p.2).2 h1]
      exact hpB
    · rintro ⟨h1, h2⟩
      refine ⟨?_, (h p.1 p.2).1.2 h1⟩
      change P.record p.1 p.2 ∈ B
      rw [(h p.1 p.2).2 h1]
      exact h2
  have hres : ∀ F : Finset I,
      Measurable fun p : Ξ × (I → S) => (p.1, restrictTo (S := fun _ => S) (F : Set I) p.2) :=
    fun F => measurable_fst.prodMk ((measurable_restrictTo' _).comp measurable_snd)
  have hAm : ∀ F, MeasurableSet (A F) := by
    intro F
    obtain ⟨C, hC, h⟩ := hrec F Set.univ MeasurableSet.univ
    rw [Set.preimage_univ, Set.univ_inter] at h
    rw [h]
    exact hres F hC
  have hGp : Integrable (fun p : Ξ × (I → S) => G p.2) (ν.prod Q) := hG.comp_snd ν
  have hcp : ∀ F : Finset I,
      Integrable (fun p : Ξ × (I → S) => coordProj Q G (F : Set I) p.2) (ν.prod Q) := fun F =>
    (integrable_condExp : Integrable (coordProj Q G (F : Set I)) Q).comp_snd ν
  -- on one piece
  have hpiece : ∀ F : Finset I, ∀ B : Set (Record Ξ fun _ : I => S), MeasurableSet B →
      ∫ p in P.recordMap ⁻¹' B ∩ A F, Φ p ∂ν.prod Q =
        ∫ p in P.recordMap ⁻¹' B ∩ A F, G p.2 ∂ν.prod Q := by
    intro F B hB
    have hms : MeasurableSet (P.recordMap ⁻¹' B ∩ A F) := (hPm hB).inter (hAm F)
    have h1 : ∫ p in P.recordMap ⁻¹' B ∩ A F, Φ p ∂ν.prod Q =
        ∫ p in P.recordMap ⁻¹' B ∩ A F, coordProj Q G (F : Set I) p.2 ∂ν.prod Q :=
      setIntegral_congr_fun hms fun p hp => by
        simp only [hΦ, hp.2.2]
    obtain ⟨C, hC, h⟩ := hrec F B hB
    have h2 : ∀ f : (I → S) → ℝ, Integrable f Q →
        ∫ p in P.recordMap ⁻¹' B ∩ A F, f p.2 ∂ν.prod Q =
          ∫ ξ, ∫ x in restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C),
            f x ∂Q ∂ν := by
      intro f hf
      rw [← integral_indicator hms, integral_prod _ ((hf.comp_snd ν).indicator hms)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have h3 : MeasurableSet
          (restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C)) :=
        measurable_restrictTo' _ (measurable_prodMk_left hC)
      change ∫ x, _ ∂Q = ∫ x in _, f x ∂Q
      rw [← integral_indicator h3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      rw [h]
      rfl
    rw [h1, h2 (coordProj Q G (F : Set I)) integrable_condExp, h2 G hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    exact setIntegral_condExp (comap_restrictTo_le (F : Set I)) hG
      ⟨_, measurable_prodMk_left hC, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro F F' hne
    refine Set.disjoint_left.2 fun p hp hp' => hne ?_
    exact Finset.coe_injective (hp.2.symm.trans hp'.2)
  have hcover : ∀ᵐ p ∂ν.prod Q, p ∈ ⋃ F, A F := by
    filter_upwards [hP] with p hp
    refine Set.mem_iUnion.2 ⟨(P.record p.1 p.2).finite_queried.toFinset, hp, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have hΦi : Integrable Φ (ν.prod Q) := by
    have h1 : AEStronglyMeasurable Φ (ν.prod Q) := hΦm.mono hle
    refine ⟨h1, ?_⟩
    have h2 : ∫⁻ p, ‖Φ p‖ₑ ∂ν.prod Q ≤ ∫⁻ p, ‖G p.2‖ₑ ∂ν.prod Q := by
      have hsplit : ∀ f : Ξ × (I → S) → ℝ≥0∞,
          ∫⁻ p, f p ∂ν.prod Q = ∑' F, ∫⁻ p in A F, f p ∂ν.prod Q := by
        intro f
        rw [← lintegral_iUnion hAm hdisj, ← setLIntegral_univ]
        refine setLIntegral_congr (Filter.EventuallyEq.symm ?_)
        exact Filter.eventuallyEqSet_univ.2 hcover
      rw [hsplit, hsplit fun p => ‖G p.2‖ₑ]
      refine ENNReal.tsum_le_tsum fun F => ?_
      have h3 : ∫⁻ p in A F, ‖Φ p‖ₑ ∂ν.prod Q =
          ∫⁻ p in A F, ‖coordProj Q G (F : Set I) p.2‖ₑ ∂ν.prod Q :=
        setLIntegral_congr_fun (hAm F) fun p hp => by
          simp only [hΦ, hp.2]
      obtain ⟨C, hC, h⟩ := hrec F Set.univ MeasurableSet.univ
      rw [Set.preimage_univ, Set.univ_inter] at h
      have h4 : ∀ f : (I → S) → ℝ, AEStronglyMeasurable f Q →
          ∫⁻ p in A F, ‖f p.2‖ₑ ∂ν.prod Q =
            ∫⁻ ξ, ∫⁻ x in restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C),
              ‖f x‖ₑ ∂Q ∂ν := by
        intro f hf
        rw [← lintegral_indicator (hAm F),
          lintegral_prod _ ((hf.comp_snd (μ := ν)).enorm.indicator (hAm F))]
        refine lintegral_congr fun ξ => ?_
        have h5 : MeasurableSet
            (restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C)) :=
          measurable_restrictTo' _ (measurable_prodMk_left hC)
        rw [← lintegral_indicator h5]
        refine lintegral_congr fun x => ?_
        rw [h]
        rfl
      rw [h3, h4 (coordProj Q G (F : Set I)) integrable_condExp.aestronglyMeasurable,
        h4 G hG.aestronglyMeasurable]
      refine lintegral_mono fun ξ => ?_
      have h6 : MeasurableSet[MeasurableSpace.comap
          (restrictTo (S := fun _ => S) (F : Set I)) inferInstance]
          (restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C)) :=
        ⟨_, measurable_prodMk_left hC, rfl⟩
      have h7 : (restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C)).indicator
          (coordProj Q G (F : Set I)) =ᵐ[Q] Q[(restrictTo (S := fun _ => S) (F : Set I) ⁻¹'
            (Prod.mk ξ ⁻¹' C)).indicator G |
              MeasurableSpace.comap (restrictTo (S := fun _ => S) (F : Set I)) inferInstance] :=
        (condExp_indicator hG h6).symm
      have h8 := eLpNorm_condExp_le_eLpNorm
        (μ := Q) (m := MeasurableSpace.comap
          (restrictTo (S := fun _ => S) (F : Set I)) inferInstance)
        ((restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C)).indicator G)
        (le_refl 1)
      have h9 : MeasurableSet
          (restrictTo (S := fun _ => S) (F : Set I) ⁻¹' (Prod.mk ξ ⁻¹' C)) :=
        comap_restrictTo_le _ _ h6
      rw [← eLpNorm_congr_ae h7, eLpNorm_one_eq_lintegral_enorm
          ((measurable_coordProj Q G _).aestronglyMeasurable.indicator h9),
        eLpNorm_one_eq_lintegral_enorm (hG.aestronglyMeasurable.indicator h9)] at h8
      rw [← lintegral_indicator h9, ← lintegral_indicator h9]
      simpa only [enorm_indicator_eq_indicator_enorm] using h8
    exact h2.trans_lt hGp.hasFiniteIntegral
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hGp
    (fun B _ _ => hΦi.integrableOn) (fun B hB _ => ?_) hΦm).symm
  obtain ⟨B', hB', rfl⟩ := hB
  have hsplit : ∀ f : Ξ × (I → S) → ℝ, Integrable f (ν.prod Q) →
      ∫ p in P.recordMap ⁻¹' B', f p ∂ν.prod Q =
        ∑' F, ∫ p in P.recordMap ⁻¹' B' ∩ A F, f p ∂ν.prod Q := by
    intro f hf
    rw [← integral_iUnion (fun F => (hPm hB').inter (hAm F))
      (hdisj.mono fun _ _ h => h.mono Set.inter_subset_right Set.inter_subset_right)
      hf.integrableOn, ← Set.inter_iUnion]
    refine setIntegral_congr_set ?_
    filter_upwards [hcover] with p hp
    change (p ∈ P.recordMap ⁻¹' B') = (p ∈ P.recordMap ⁻¹' B' ∩ ⋃ F, A F)
    simp only [Set.mem_inter_iff, hp, and_true]
  rw [hsplit Φ hΦi, hsplit _ hGp]
  exact tsum_congr fun F => hpiece F B' hB'

end HDHC.H7
