module

public import HDHC.Defs.Walk.Record
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Independence on distant sets of cells

Helper of `MomentAmplification.Stmt` (node C13a).

A variable that is measurable for the law and depends, on a set of full measure, only on a part
`T` of the sample is almost surely a measurable function of `T`. Range dependence of an array
gives mutual independence of the parts on any family of pairwise distant sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.CompactK2

/-- The conditional distribution of the sample given `T` gives a measurable factorization. -/
theorem exists_measurable_comp_ae {Ω P : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace P] [StandardBorelSpace P] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : Ω → P} (hT : Measurable T) {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {Q : Ω → Prop}
    (hQ : ∀ᵐ x ∂μ, Q x) (hdep : ∀ x x', Q x → Q x' → T x = T x' → X x = X x') :
    ∃ g : P → ℝ≥0∞, Measurable g ∧ X =ᵐ[μ] fun x => g (T x) := by
  set X' := hX.mk X with hX'
  have hX'm : Measurable X' := hX.measurable_mk
  have hgood : ∀ᵐ x ∂μ, Q x ∧ X x = X' x := hQ.and hX.ae_eq_mk
  set E : Set Ω := (toMeasurable μ {x | ¬(Q x ∧ X x = X' x)})ᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hE0 : μ Eᶜ = 0 := by
    rw [hE, compl_compl, measure_toMeasurable]
    exact ae_iff.1 hgood
  have hEg : ∀ x ∈ E, Q x ∧ X x = X' x := by
    intro x hx
    by_contra h
    exact hx (subset_toMeasurable μ _ h)
  set κ := condDistrib id T μ with hκ
  set g : P → ℝ≥0∞ := fun p => ∫⁻ x, X' x ∂κ p with hg
  have hgm : Measurable g := hX'm.lintegral_kernel
  set A : Set (P × Ω) := {w | T w.2 = w.1 ∧ w.2 ∈ E} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst).inter (measurable_snd hEm)
  have hpair : Measurable fun x : Ω => (T x, id x) := hT.prodMk measurable_id
  have h1 : ∀ᵐ w ∂((μ.map T) ⊗ₘ κ), w ∈ A := by
    rw [hκ, compProd_map_condDistrib hT.aemeasurable aemeasurable_id]
    refine (ae_map_iff (p := fun w => w ∈ A) hpair.aemeasurable hAm).2 ?_
    have h2 : ∀ᵐ x ∂μ, x ∈ E := ae_iff.2 hE0
    filter_upwards [h2] with x hx using ⟨rfl, hx⟩
  have h3 : ∀ᵐ p ∂(μ.map T), ∀ x ∈ E, T x = p → g p = X' x := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with p hp x hx hxp
    have h4 : ∀ᵐ y ∂κ p, X' y = X' x := by
      filter_upwards [hp] with y hy
      rw [← (hEg y hy.2).2, ← (hEg x hx).2]
      exact hdep y x (hEg y hy.2).1 (hEg x hx).1 (hy.1.trans hxp.symm)
    rw [hg]
    simp only
    rw [lintegral_congr_ae h4, lintegral_const, measure_univ, mul_one]
  have h5 := ae_of_ae_map hT.aemeasurable h3
  have h6 : ∀ᵐ x ∂μ, x ∈ E := ae_iff.2 hE0
  refine ⟨g, hgm, ?_⟩
  filter_upwards [h5, h6] with x hx hxE
  rw [hx x hxE rfl, (hEg x hxE).2]

/-- Range dependence gives mutual independence of the parts on pairwise distant sets. -/
theorem iIndepFun_restrictTo {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]
    {near : I → I → Prop} {μ : Measure (∀ i, S i)} [IsProbabilityMeasure μ]
    (h : IsRangeDependent near μ) {ι : Type*} (Z : ι → Set I)
    (hfar : ∀ i j, i ≠ j → ∀ a ∈ Z i, ∀ b ∈ Z j, ¬near a b) :
    iIndepFun (fun i => restrictTo (S := S) (Z i)) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro t sets hsets
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    set W : Set I := ⋃ i ∈ t, Z i with hW
    set B : Set (∀ w : W, S w) := ⋂ i ∈ t, ⋂ (hi : i ∈ t),
      (fun (v : ∀ w : W, S w) (z : Z i) => v ⟨z.1, Set.mem_biUnion hi z.2⟩) ⁻¹' sets i with hB
    have hBm : MeasurableSet B := by
      refine t.measurableSet_biInter fun i hi => MeasurableSet.iInter fun hi' => ?_
      exact (Measurable.of_eval fun z => measurable_pi_apply _)
        (hsets i (Finset.mem_insert_of_mem hi))
    have hBeq : ⋂ i ∈ t, restrictTo (S := S) (Z i) ⁻¹' sets i = restrictTo (S := S) W ⁻¹' B := by
      ext x
      simp only [hB, Set.mem_iInter, Set.preimage_iInter, Set.mem_preimage]
      constructor
      · intro hx i hi _
        exact hx i hi
      · intro hx i hi
        exact hx i hi hi
    have hind := h (Z a) W fun u hu v hv => by
      obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 hv
      exact hfar a i (fun hai => ha (hai ▸ hi)) u hu v hvi
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hBeq,
      hind.measure_inter_preimage_eq_mul _ _ (hsets a (Finset.mem_insert_self a t)) hBm, ← hBeq,
      ih fun i hi => hsets i (Finset.mem_insert_of_mem hi)]

end HDHC.CompactK2
