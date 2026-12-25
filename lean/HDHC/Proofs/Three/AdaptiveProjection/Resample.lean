module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging a function of an independent array over the coordinates not read

Helpers for `AdaptiveProjection.Stmt`. The array has the product law `Q = ⊗ μ i`. For a finite set
`t` of indices, `condMean μ F t x` is the mean of `F` when the coordinates off `t` are drawn again;
it is the conditional mean of `F` given the coordinates in `t`. The only property that is used is
`integral_mul_condMean`: against a function of the coordinates in `u`, the mean over `v` can be
replaced by the mean over `u ∩ v`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_piecewise_pair (v : Finset I) :
    Measurable fun p : (∀ i, S i) × (∀ i, S i) => v.piecewise p.1 p.2 := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ v
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact (measurable_pi_apply i).comp measurable_snd

/-- Exchanging the coordinates off `v` of two independent arrays preserves their law. -/
theorem measurePreserving_exchange (v : Finset I) :
    MeasurePreserving (fun p : (∀ i, S i) × (∀ i, S i) =>
        (v.piecewise p.1 p.2, v.piecewise p.2 p.1))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) := by
  have hm : Measurable fun p : (∀ i, S i) × (∀ i, S i) =>
      (v.piecewise p.1 p.2, v.piecewise p.2 p.1) :=
    (measurable_piecewise_pair v).prodMk ((measurable_piecewise_pair v).comp measurable_swap)
  refine ⟨hm, ?_⟩
  let C : Set (Set (∀ i, S i)) := squareCylinders fun i => {s : Set (S i) | MeasurableSet s}
  have hC : IsPiSystem C :=
    isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ
  have huniv : Set.univ ∈ C := ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp⟩
  have hspan : (Measure.infinitePi μ).FiniteSpanningSetsIn C :=
    ⟨fun _ => Set.univ, fun _ => huniv, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩
  refine (Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    hC hC hspan hspan ?_).symm
  rintro _ ⟨a, A, hA, rfl⟩ _ ⟨b, B, hB, rfl⟩
  classical
  -- both boxes over the same finite set of indices
  have ext_box : ∀ (a c : Finset I) (A : ∀ i, Set (S i)), a ⊆ c →
      (a : Set I).pi A = (c : Set I).pi fun i => if i ∈ a then A i else Set.univ := by
    intro a c A hac
    ext x
    simp only [Set.mem_pi, Finset.mem_coe]
    refine ⟨fun h i _ => ?_, fun h i hi => ?_⟩
    · split_ifs with hi
      exacts [h i hi, Set.mem_univ _]
    · have := h i (hac hi)
      rwa [ite_eq_left hi] at this
  have key : ∀ (s : Finset I) (A B : ∀ i, Set (S i)), (∀ i, MeasurableSet (A i)) →
      (∀ i, MeasurableSet (B i)) →
      Measure.map (fun p : (∀ i, S i) × (∀ i, S i) =>
          (v.piecewise p.1 p.2, v.piecewise p.2 p.1))
        ((Measure.infinitePi μ).prod (Measure.infinitePi μ))
        ((s : Set I).pi A ×ˢ (s : Set I).pi B) =
      Measure.infinitePi μ ((s : Set I).pi A) * Measure.infinitePi μ ((s : Set I).pi B) := by
    intro s A B hA hB
    have hpre : (fun p : (∀ i, S i) × (∀ i, S i) =>
          (v.piecewise p.1 p.2, v.piecewise p.2 p.1)) ⁻¹'
        ((s : Set I).pi A ×ˢ (s : Set I).pi B) =
        (s : Set I).pi (fun i => if i ∈ v then A i else B i) ×ˢ
          (s : Set I).pi (fun i => if i ∈ v then B i else A i) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, ← forall₂_and]
      refine forall₂_congr fun i _ => ?_
      by_cases hi : i ∈ v
      · simp [hi]
      · simp [hi, and_comm]
    have hA' : ∀ i ∈ s, MeasurableSet (if i ∈ v then A i else B i) := fun i _ => by
      split_ifs
      exacts [hA i, hB i]
    have hB' : ∀ i ∈ s, MeasurableSet (if i ∈ v then B i else A i) := fun i _ => by
      split_ifs
      exacts [hB i, hA i]
    rw [Measure.map_apply hm ((MeasurableSet.pi s.countable_toSet fun i _ => hA i).prod
        (MeasurableSet.pi s.countable_toSet fun i _ => hB i)), hpre, Measure.prod_prod,
      Measure.infinitePi_pi μ hA', Measure.infinitePi_pi μ hB',
      Measure.infinitePi_pi μ fun i _ => hA i, Measure.infinitePi_pi μ fun i _ => hB i,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    exacts [rfl, mul_comm _ _]
  rw [ext_box a (a ∪ b) A Finset.subset_union_left, ext_box b (a ∪ b) B Finset.subset_union_right]
  refine key _ _ _ (fun i => ?_) fun i => ?_
  · split_ifs
    exacts [hA i (Set.mem_univ _), MeasurableSet.univ]
  · split_ifs
    exacts [hB i (Set.mem_univ _), MeasurableSet.univ]

theorem measurePreserving_piecewise (v : Finset I) :
    MeasurePreserving (fun p : (∀ i, S i) × (∀ i, S i) => v.piecewise p.1 p.2)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) :=
  measurePreserving_fst.comp (measurePreserving_exchange μ v)

/-- The mean of `F` when the coordinates off `t` are drawn again. -/
noncomputable def condMean (F : (∀ i, S i) → ℝ) (t : Finset I) (x : ∀ i, S i) : ℝ :=
  ∫ y, F (t.piecewise x y) ∂Measure.infinitePi μ

variable {μ} {F : (∀ i, S i) → ℝ}

theorem measurable_condMean (hF : Measurable F) (t : Finset I) :
    Measurable (condMean μ F t) :=
  (StronglyMeasurable.integral_prod_right'
    (hF.comp (measurable_piecewise_pair t)).stronglyMeasurable).measurable

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem dependsOn_condMean (F : (∀ i, S i) → ℝ) (t : Finset I) :
    DependsOn (condMean μ F t) (t : Set I) := by
  intro x x' h
  refine integral_congr_ae (.of_forall fun y => congrArg F (funext fun i => ?_))
  by_cases hi : i ∈ t
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact h i hi
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem condMean_empty (F : (∀ i, S i) → ℝ) (x : ∀ i, S i) :
    condMean μ F ∅ x = ∫ y, F y ∂Measure.infinitePi μ := by
  simp [condMean]

theorem memLp_condMean (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (t : Finset I) : MemLp (condMean μ F t) 2 (Measure.infinitePi μ) := by
  have h2 : MemLp (fun p : (∀ i, S i) × (∀ i, S i) => F (t.piecewise p.1 p.2)) 2
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) :=
    hF2.comp_measurePreserving (measurePreserving_piecewise μ t)
  have hsq := h2.integrable_sq
  refine (memLp_two_iff_integrable_sq (measurable_condMean hF t).aestronglyMeasurable).2 ?_
  refine hsq.integral_prod_left.mono'
    ((measurable_condMean hF t).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hsq.prod_right_ae] with x hx
  have hx2 : MemLp (fun y => F (t.piecewise x y)) 2 (Measure.infinitePi μ) :=
    (memLp_two_iff_integrable_sq
      (hF.comp ((measurable_piecewise_pair t).comp measurable_prodMk_left)).aestronglyMeasurable).2
      hx
  have h1 := ProbabilityTheory.variance_nonneg (fun y => F (t.piecewise x y))
    (Measure.infinitePi μ)
  rw [ProbabilityTheory.variance_eq_sub hx2, sub_nonneg] at h1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h1

/-- Against a function of the coordinates in `u`, the mean over `v` can be replaced by the mean
over `u ∩ v`, and `F` itself by the mean over `u`. -/
theorem integral_mul_condMean (hF2 : MemLp F 2 (Measure.infinitePi μ))
    {H : (∀ i, S i) → ℝ} (hH2 : MemLp H 2 (Measure.infinitePi μ))
    {u : Finset I} (hu : DependsOn H (u : Set I)) :
    (∀ v, ∫ x, H x * condMean μ F v x ∂Measure.infinitePi μ =
        ∫ x, H x * condMean μ F (u ∩ v) x ∂Measure.infinitePi μ) ∧
      ∫ x, H x * F x ∂Measure.infinitePi μ =
        ∫ x, H x * condMean μ F u x ∂Measure.infinitePi μ := by
  set Q := Measure.infinitePi μ with hQ
  let G : Finset I → ℝ := fun v => ∫ p, H (v.piecewise p.1 p.2) * F p.1 ∂Q.prod Q
  have hint : ∀ v : Finset I,
      Integrable (fun p : (∀ i, S i) × (∀ i, S i) => H (v.piecewise p.1 p.2) * F p.1) (Q.prod Q) :=
    fun v => (hH2.comp_measurePreserving (measurePreserving_piecewise μ v)).integrable_mul
      (hF2.comp_measurePreserving measurePreserving_fst)
  have A : ∀ v, ∫ x, H x * condMean μ F v x ∂Q = G v := by
    intro v
    have hint' : Integrable (fun p : (∀ i, S i) × (∀ i, S i) => H p.1 * F (v.piecewise p.1 p.2))
        (Q.prod Q) :=
      (hH2.comp_measurePreserving measurePreserving_fst).integrable_mul
        (hF2.comp_measurePreserving (measurePreserving_piecewise μ v))
    have h1 : ∫ x, H x * condMean μ F v x ∂Q = ∫ p, H p.1 * F (v.piecewise p.1 p.2) ∂Q.prod Q := by
      rw [integral_prod _ hint']
      exact integral_congr_ae (.of_forall fun x => (integral_const_mul _ _).symm)
    have hΦ := measurePreserving_exchange μ v
    have h2 : ∫ p, H (v.piecewise p.1 p.2) * F p.1 ∂Q.prod Q =
        ∫ p, H p.1 * F (v.piecewise p.1 p.2) ∂Q.prod Q := by
      conv_lhs => rw [← hΦ.map_eq]
      rw [integral_map hΦ.measurable.aemeasurable]
      · refine integral_congr_ae (.of_forall fun p => ?_)
        have : v.piecewise (v.piecewise p.1 p.2) (v.piecewise p.2 p.1) = p.1 := by
          funext i
          by_cases hi : i ∈ v <;> simp [Finset.piecewise, hi]
        simp only [this]
      · rw [hΦ.map_eq]
        exact (hint v).aestronglyMeasurable
    exact h1.trans h2.symm
  have B : ∀ v, G v = G (u ∩ v) := by
    intro v
    refine integral_congr_ae (.of_forall fun p => ?_)
    have : H (v.piecewise p.1 p.2) = H ((u ∩ v).piecewise p.1 p.2) := by
      refine hu fun i hi => ?_
      have hi' : i ∈ u := hi
      by_cases hv : i ∈ v <;> simp [Finset.piecewise, hv, hi']
    simp only [this]
  refine ⟨fun v => by rw [A, B, ← A], ?_⟩
  rw [A]
  have h3 : ∫ p, H p.1 * F p.1 ∂Q.prod Q = ∫ x, H x * F x ∂Q := by
    rw [integral_fun_fst (fun x => H x * F x)]
    simp
  rw [← h3]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have : H (u.piecewise p.1 p.2) = H p.1 :=
    hu fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi
  simp only [this]

end HDHC.AdaptiveProjection
