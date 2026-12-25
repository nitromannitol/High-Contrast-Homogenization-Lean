module

public import HDHC.Proofs.Three.AdaptiveProjection.FixedSeeds
public import HDHC.Proofs.Walk.RecordLocality.Sequences
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The law of one round

Helpers for `AdaptiveProjection.Stmt`. In one round the reading `a` is chosen with probability `w_a
/ N`, or none, together with all seeds (`roundLaw`, `roundReading`). The means over one round of the
increments, of the indicator that an index is not read, and of the energy are the weighted sums,
divided by `N`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

open RecordW1

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {μ : ∀ i, Measure (S i)} {F : (∀ i, S i) → ℝ} {A : Finset I}
  {J : Type*} [Fintype J] {Ξ : J → Type*} [∀ a, MeasurableSpace (Ξ a)]
  (ν : ∀ a, Measure (Ξ a)) (w : J → ℝ) (N : ℝ)
  (L : ∀ a, Ξ a → (∀ i, S i) → List I)

/-- The probability of the choice `o`. -/
noncomputable def choiceProb (o : Option J) : ℝ := o.elim (1 - (∑ a, w a) / N) fun a => w a / N

/-- The law of one round: the choice and all seeds. -/
noncomputable def roundLaw : Measure (Σ _ : Option J, ∀ a, Ξ a) :=
  ∑ o, ENNReal.ofReal (choiceProb w N o) • (Measure.pi ν).map (Sigma.mk o)

/-- The reading of one round: the chosen one, or none. -/
def roundReading (θ : Σ _ : Option J, ∀ a, Ξ a) (x : ∀ i, S i) : List I :=
  θ.1.elim [] fun a => L a (θ.2 a) x

variable {ν w N L} [∀ a, IsProbabilityMeasure (ν a)]

theorem choiceProb_nonneg (hw : ∀ a, 0 ≤ w a) (hN : 0 < N) (hwN : ∑ a, w a ≤ N) (o : Option J) :
    0 ≤ choiceProb w N o := by
  cases o with
  | none => exact sub_nonneg.2 ((div_le_one hN).2 hwN)
  | some a => exact div_nonneg (hw a) hN.le

theorem isProbabilityMeasure_roundLaw (hw : ∀ a, 0 ≤ w a) (hN : 0 < N) (hwN : ∑ a, w a ≤ N) :
    IsProbabilityMeasure (roundLaw ν w N) := by
  have hq1 : ∑ o, choiceProb w N o = 1 := by
    rw [Fintype.sum_option]
    simp only [choiceProb, Option.elim_none, Option.elim_some, ← Finset.sum_div]
    ring
  refine ⟨?_⟩
  have : ∀ o : Option J, ((Measure.pi ν).map (Sigma.mk (β := fun _ => ∀ a, Ξ a) o)) Set.univ = 1 :=
    fun o => by
      rw [Measure.map_apply (measurable_sigmaMk o) .univ, Set.preimage_univ, measure_univ]
  simp only [roundLaw, Measure.finsetSum_apply, Measure.smul_apply, this, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => choiceProb_nonneg hw hN hwN o, hq1,
    ENNReal.ofReal_one]

/-- The mean over one round of a function of the chosen seed. -/
theorem integral_roundLaw (hw : ∀ a, 0 ≤ w a) (hN : 0 < N) (hwN : ∑ a, w a ≤ N)
    {g : (Σ _ : Option J, ∀ a, Ξ a) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ θ, ‖g θ‖ ≤ C)
    (h0 : ℝ) (h : ∀ a, Ξ a → ℝ) (hh : ∀ a, Measurable (h a))
    (g0 : ∀ ξ, g ⟨none, ξ⟩ = h0) (g1 : ∀ a ξ, g ⟨some a, ξ⟩ = h a (ξ a)) :
    ∫ θ, g θ ∂roundLaw ν w N =
      (1 - (∑ a, w a) / N) * h0 + (∑ a, w a * ∫ ξ, h a ξ ∂ν a) / N := by
  have hint : ∀ o : Option J, Integrable g
      ((Measure.pi ν).map (Sigma.mk (β := fun _ => ∀ a, Ξ a) o)) := fun o => by
    have : IsProbabilityMeasure ((Measure.pi ν).map (Sigma.mk (β := fun _ => ∀ a, Ξ a) o)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_sigmaMk o).aemeasurable).2 inferInstance
    exact Integrable.of_bound hg.aestronglyMeasurable C (.of_forall hC)
  rw [roundLaw, integral_finsetSum_measure fun o _ => (hint o).smul_measure ENNReal.ofReal_ne_top,
    Fintype.sum_option]
  have e : ∀ o : Option J, ∫ θ, g θ ∂(ENNReal.ofReal (choiceProb w N o) •
      (Measure.pi ν).map (Sigma.mk o)) = choiceProb w N o * ∫ ξ, g ⟨o, ξ⟩ ∂Measure.pi ν := by
    intro o
    rw [integral_smul_measure, ENNReal.toReal_ofReal (choiceProb_nonneg hw hN hwN o),
      integral_map (measurable_sigmaMk o).aemeasurable hg.aestronglyMeasurable, smul_eq_mul]
  have ha : ∀ a, ∫ ξ, h a (ξ a) ∂Measure.pi ν = ∫ ξ, h a ξ ∂ν a := fun a =>
    integral_comp_eval (μ := ν) (i := a) (hh a).aestronglyMeasurable
  rw [e none, Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => e (some a)]
  simp only [g0, g1, integral_const, probReal_univ, one_smul, ha, choiceProb,
    Option.elim_none, Option.elim_some]
  refine congrArg _ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq I] [∀ i, MeasurableSpace (S i)] [Fintype J] [∀ a, MeasurableSpace (Ξ a)] in
theorem isReading_roundReading (hL : ∀ a ξ, IsReading A (L a ξ))
    (θ : Σ _ : Option J, ∀ a, Ξ a) : IsReading A (roundReading L θ) := by
  obtain ⟨_ | a, ξ⟩ := θ
  · exact ⟨fun _ => List.nodup_nil, fun _ i h => absurd h List.not_mem_nil, fun _ _ _ => rfl,
      fun _ _ _ _ _ h => h⟩
  · exact hL a (ξ a)

omit [DecidableEq I] in
theorem measurableSet_roundReading
    (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l}) (l : List I) :
    MeasurableSet
      {p : (Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i | roundReading L p.1 p.2 = l} := by
  have h : ∀ o : Option J, MeasurableSet
      {q : (∀ a, Ξ a) × ∀ i, S i | roundReading L ⟨o, q.1⟩ q.2 = l} := by
    rintro (_ | a)
    · exact MeasurableSet.const ([] = l)
    · have hv : Measurable fun q : (∀ a, Ξ a) × ∀ i, S i => (q.1 a, q.2) :=
        ((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd
      exact hv (hm a l)
  have hmeas : Measurable fun p : (Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i => p.1.2 :=
    (measurable_of_sigma (f := fun θ : Σ _ : Option J, ∀ a, Ξ a => θ.2) fun _ =>
      measurable_id).comp measurable_fst
  have hfst : ∀ o : Option J, MeasurableSet
      {p : (Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i | p.1.1 = o} := by
    intro o
    classical
    refine measurable_fst (measurableSet_of_sigma (s := {θ : Σ _ : Option J, ∀ a, Ξ a | θ.1 = o})
      fun o' => ?_)
    exact MeasurableSet.const (o' = o)
  have e : {p : (Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i | roundReading L p.1 p.2 = l} =
      ⋃ o : Option J, {p | p.1.1 = o} ∩
        (fun p => (p.1.2, p.2)) ⁻¹' {q | roundReading L ⟨o, q.1⟩ q.2 = l} := by
    ext ⟨⟨o, ξ⟩, x⟩
    simp
  rw [e]
  exact .iUnion fun o => (hfst o).inter ((hmeas.prodMk measurable_snd) (h o))

variable [∀ i, IsProbabilityMeasure (μ i)] [Countable I]

/-- The mean over one round of an increment. -/
theorem integral_incr_roundReading (hF : Measurable F) (hw : ∀ a, 0 ≤ w a) (hN : 0 < N)
    (hwN : ∑ a, w a ≤ N) (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l})
    (i : I) (x : ∀ i, S i) :
    ∫ θ, incr μ F A (roundReading L θ) i x ∂roundLaw ν w N =
      (∑ a, w a * ∫ ξ, incr μ F A (L a ξ) i x ∂ν a) / N := by
  rw [integral_roundLaw hw hN hwN (C := envelope μ F A i x) ?_ (fun θ => abs_incr_le _ _ _) 0
    (fun a ξ => incr μ F A (L a ξ) i x) ?_ (fun _ => incr_of_notMem List.not_mem_nil)
    (fun _ _ => rfl), mul_zero, zero_add]
  · exact (measurable_incr_joint hF (measurableSet_roundReading hm) i).comp measurable_prodMk_right
  · exact fun a => (measurable_incr_joint hF (hm a) i).comp measurable_prodMk_right

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The mean over one round of the indicator that `i` is not read. -/
theorem integral_notMem_roundReading (hw : ∀ a, 0 ≤ w a) (hN : 0 < N) (hwN : ∑ a, w a ≤ N)
    (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l}) (i : I) (x : ∀ i, S i) :
    ∫ θ, (if i ∈ roundReading L θ x then (0 : ℝ) else 1) ∂roundLaw ν w N =
      1 - load ν w L i x / N := by
  have hs : ∀ a, MeasurableSet {ξ | i ∈ L a ξ x} := fun a =>
    (measurable_prodMk_right (y := x)) (measurableSet_mem_reading (hm a) i)
  have hb : ∀ (p : Prop) [Decidable p], ‖(if p then (0 : ℝ) else 1)‖ ≤ 1 := fun p _ => by
    split_ifs <;> simp
  have ha : ∀ a, ∫ ξ, (if i ∈ L a ξ x then (0 : ℝ) else 1) ∂ν a =
      1 - (ν a).real {ξ | i ∈ L a ξ x} := by
    intro a
    have : (fun ξ => if i ∈ L a ξ x then (0 : ℝ) else 1) = {ξ | i ∈ L a ξ x}ᶜ.indicator 1 := by
      funext ξ
      by_cases h : i ∈ L a ξ x <;> simp [h]
    rw [this, integral_indicator_one (hs a).compl, probReal_compl_eq_one_sub (hs a)]
  have hg : Measurable fun θ : Σ _ : Option J, ∀ a, Ξ a =>
      (if i ∈ roundReading L θ x then (0 : ℝ) else 1) :=
    Measurable.ite ((measurable_prodMk_right (y := x))
      (measurableSet_mem_reading (measurableSet_roundReading hm) i))
      measurable_const measurable_const
  have h := integral_roundLaw (ν := ν) hw hN hwN
    (g := fun θ => if i ∈ roundReading L θ x then (0 : ℝ) else 1) hg (C := 1)
    (fun θ => hb (i ∈ roundReading L θ x)) 1
    (fun a ξ => if i ∈ L a ξ x then (0 : ℝ) else 1)
    (fun a => Measurable.ite (hs a) measurable_const measurable_const)
    (fun _ => ite_eq_right List.not_mem_nil) (fun _ _ => rfl)
  rw [h]
  simp only [ha, mul_one, mul_sub, Finset.sum_sub_distrib, load]
  ring

/-- The energy of a reading is measurable in a parameter. -/
theorem measurable_integral_incr_sq {Y : Type*} [MeasurableSpace Y] (hF : Measurable F)
    {M : Y → (∀ i, S i) → List I} (hM : ∀ l, MeasurableSet {p : Y × ∀ i, S i | M p.1 p.2 = l})
    (i : I) : Measurable fun y => ∫ x, incr μ F A (M y) i x ^ 2 ∂Measure.infinitePi μ :=
  (StronglyMeasurable.integral_prod_right' (ν := Measure.infinitePi μ)
    ((measurable_incr_joint hF hM i).pow_const 2).stronglyMeasurable).measurable

/-- The mean over one round of the energy of the reading. -/
theorem integral_energy_roundReading (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hw : ∀ a, 0 ≤ w a) (hN : 0 < N)
    (hwN : ∑ a, w a ≤ N) (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l}) :
    ∫ θ, (∑ i ∈ A, ∫ x, incr μ F A (roundReading L θ) i x ^ 2 ∂Measure.infinitePi μ)
        ∂roundLaw ν w N = energy μ F A ν w L / N := by
  set Q := Measure.infinitePi μ
  have hmθ : ∀ θ l, MeasurableSet {x | roundReading L θ x = l} := fun θ l =>
    measurable_prodMk_left (x := θ) (measurableSet_roundReading hm l)
  have hbound : ∀ (M : (∀ i, S i) → List I), (∀ l, MeasurableSet {x | M x = l}) → ∀ i,
      ‖∫ x, incr μ F A M i x ^ 2 ∂Q‖ ≤ ∫ x, envelope μ F A i x ^ 2 ∂Q := by
    intro M hM i
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    refine integral_mono (memLp_incr hF hF2 hM i).integrable_sq
      (memLp_envelope hF hF2 i).integrable_sq fun x => ?_
    exact sq_le_sq' (abs_le.1 (abs_incr_le _ _ _)).1 (abs_le.1 (abs_incr_le _ _ _)).2
  have hi : ∀ a i, Integrable (fun ξ => ∫ x, incr μ F A (L a ξ) i x ^ 2 ∂Q) (ν a) := fun a i =>
    Integrable.of_bound (measurable_integral_incr_sq hF (hm a) i).aestronglyMeasurable _
      (.of_forall fun ξ => hbound _ (fun l => measurable_prodMk_left (x := ξ) (hm a l)) i)
  rw [integral_roundLaw hw hN hwN
    (C := ∑ i ∈ A, ∫ x, envelope μ F A i x ^ 2 ∂Q)
    (Finset.measurable_sum _ fun i _ =>
      measurable_integral_incr_sq hF (measurableSet_roundReading hm) i)
    (fun θ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hbound _ (hmθ θ) i)) 0
    (fun a ξ => ∑ i ∈ A, ∫ x, incr μ F A (L a ξ) i x ^ 2 ∂Q)
    (fun a => Finset.measurable_sum _ fun i _ => measurable_integral_incr_sq hF (hm a) i)
    (fun ξ => Finset.sum_eq_zero fun i _ => ?_) (fun _ _ => rfl), mul_zero, zero_add, energy]
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun i _ => hi a i]
  · have : ∀ x : ∀ i, S i, incr μ F A (roundReading L ⟨none, ξ⟩) i x = 0 := fun x =>
      incr_of_notMem List.not_mem_nil
    simp [this]

end HDHC.AdaptiveProjection
