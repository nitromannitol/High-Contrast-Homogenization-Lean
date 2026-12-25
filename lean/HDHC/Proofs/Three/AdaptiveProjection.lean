module

public import HDHC.Statements.Three.AdaptiveProjection
public import HDHC.Proofs.Three.AdaptiveProjection.Core
public import HDHC.Proofs.Three.AdaptiveProjection.Procedure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The projection inequality for adaptive procedures

Proof of `AdaptiveProjection.Stmt`. The array has the product law. Each procedure lists its queries
one after the other; the record sees no more than the increments of that list
(`integral_sq_condExp_record_le`), and the energy of all these lists is bounded through independent
rounds (`energy_le`). The weights are divided by `R`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC

open AdaptiveProjection

theorem AdaptiveProjection.proof : AdaptiveProjection.Stmt := by
  intro I J _ _ S _ _ Q _ hind Ξ _ ν _ P w A hA hstop hquer F hF hF2 hF0 R hR p m
  classical
  let μ : ∀ i, Measure (S i) := fun i => Q.map fun x => x i
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hQ : Q = Measure.infinitePi μ := by
    have h := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := Q) (X := fun i x => x i)
      measurable_pi_apply).1 hind
    exact Measure.map_id.symm.trans h
  let L : ∀ a, Ξ a → (∀ i, S i) → List I := fun a ξ x => reads (P a) A ξ x A.card
  have hL : ∀ a ξ, IsReading A (L a ξ) := fun a ξ => isReading_reads (P a) A ξ
  have hm : ∀ a l, MeasurableSet {q : Ξ a × ∀ i, S i | L a q.1 q.2 = l} := fun a l =>
    measurableSet_reads (P := P a) (A := A) A.card l
  have hF2' : MemLp F 2 (Measure.infinitePi μ) := hQ ▸ hF2
  -- one procedure at a time
  set E : J → ℝ := fun a => ∑ i ∈ A, ∫ ξ, ∫ x, incr μ F A (L a ξ) i x ^ 2
    ∂Measure.infinitePi μ ∂ν a with hE
  have hE0 : ∀ a, 0 ≤ E a := fun a => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have one : ∀ a, ∫⁻ q, ENNReal.ofReal (((ν a).prod Q)[fun q => F q.2 |
        MeasurableSpace.comap (P a).recordMap inferInstance] q ^ 2) ∂(ν a).prod Q ≤
      ENNReal.ofReal (E a) := by
    intro a
    have hG : MemLp (((ν a).prod Q)[fun q => F q.2 |
        MeasurableSpace.comap (P a).recordMap inferInstance]) 2 ((ν a).prod Q) :=
      (hF2.comp_snd (ν a)).condExp one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hG.integrable_sq
      (.of_forall fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := hstop a
    have hq := hquer a
    simp only [hQ] at hs hq ⊢
    exact integral_sq_condExp_record_le hF hF2' (hQ ▸ hF0) hs hq
  -- the energy, with the weights divided by `R`
  have hR' : (0 : ℝ) < R := hR
  set wR : J → ℝ := fun a => (w a : ℝ) / R with hwR
  have hwR0 : ∀ a, 0 ≤ wR a := fun a => div_nonneg (w a).coe_nonneg hR'.le
  have main := energy_le (μ := μ) (F := F) (A := A) (ν := ν) (w := wR) (L := L) hF hF2' hwR0 hA
    hL hm
  set load0 : I → (∀ i, S i) → ℝ := load ν (fun a => (w a : ℝ)) L with hload0
  have hload : ∀ i x, load ν wR L i x = load0 i x / R := by
    intro i x
    simp only [load, hload0, hwR, Finset.sum_div, div_mul_eq_mul_div]
  have hload00 : ∀ i x, 0 ≤ load0 i x := fun i x =>
    load_nonneg (fun a => (w a).coe_nonneg) i x
  have henergy : energy μ F A ν wR L = (∑ a, (w a : ℝ) * E a) / R := by
    simp only [energy, hE, hwR, Finset.sum_div, div_mul_eq_mul_div]
  set T := ∫ x, F x ^ 2 ∂Q with hT
  set Y : (∀ i, S i) → ℝ := fun x =>
    F x ^ 2 * ∑ i ∈ A, (if (R : ℝ) < load0 i x then load0 i x else 0) with hY
  have hY0 : ∀ x, 0 ≤ Y x := fun x => mul_nonneg (sq_nonneg _) <|
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact hload00 i x
      · exact le_rfl
  have hYm : Measurable Y := by
    refine (hF.pow_const 2).mul (Finset.measurable_sum _ fun i _ => ?_)
    have h := measurable_load (ν := ν) (w := fun a => (w a : ℝ)) hm i
    exact Measurable.ite (measurableSet_lt measurable_const h) h measurable_const
  have hYint : Integrable Y Q := by
    refine (hF2.integrable_sq.mul_const (∑ _i ∈ A, ∑ a, (w a : ℝ))).mono'
      hYm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hY0 x)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
    split_ifs
    · exact load_le (fun a => (w a).coe_nonneg) i x
    · exact Finset.sum_nonneg fun a _ => (w a).coe_nonneg
  set η := ∫ x, Y x ∂Q with hη
  have hbound : ∑ a, (w a : ℝ) * E a ≤ 8 * ((m : ℝ) + 1) ^ 2 * (R * T + η) := by
    have e : ∫ x, F x ^ 2 * ∑ i ∈ A, (if 1 < load ν wR L i x then load ν wR L i x else 0)
        ∂Measure.infinitePi μ = η / R := by
      rw [← hQ, hη, ← integral_div]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hY, mul_div_assoc, Finset.sum_div, hload, one_lt_div hR', ite_div, zero_div]
    rw [henergy, e, ← hQ, ← hT, div_le_iff₀ hR'] at main
    refine main.trans_eq ?_
    change 8 * ((m : ℝ) + 1) ^ 2 * (T + η / R) * R = _
    field_simp
  -- the load is the one of the statement
  have hp : ∀ᵐ x ∂Q, ∀ i, p i x = ENNReal.ofReal (load0 i x) := by
    have h : ∀ a, ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν a, (P a).Stops ξ x ∧ ((P a).record ξ x).queried ⊆ ↑A := by
      intro a
      have h1 : ∀ᵐ q ∂(ν a).prod Q, (P a).Stops q.1 q.2 ∧ ((P a).record q.1 q.2).queried ⊆ ↑A := by
        filter_upwards [hstop a, hquer a] with q h1 h2
        exact ⟨h1, h2⟩
      exact Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := Q) (ν := ν a)).quasiMeasurePreserving.ae h1)
    filter_upwards [ae_all_iff.2 h] with x hx i
    have key : ∀ a, ν a {ξ | i ∈ ((P a).record ξ x).queried} =
        ENNReal.ofReal ((ν a).real {ξ | i ∈ L a ξ x}) := by
      intro a
      rw [ofReal_measureReal]
      refine measure_congr ?_
      filter_upwards [hx a] with ξ hξ
      rw [← toFinset_reads hξ.1 hξ.2]
      simp [L]
    simp only [p, hload0, load]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (w a).coe_nonneg measureReal_nonneg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [key, ENNReal.ofReal_mul (w a).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  -- conclusion
  have hFsq : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂Q = ENNReal.ofReal T :=
    (ofReal_integral_eq_lintegral_ofReal hF2.integrable_sq (.of_forall fun _ => sq_nonneg _)).symm
  have hsecond : ∫⁻ x, ENNReal.ofReal (F x ^ 2) *
        ∑ i ∈ A, {x | (R : ℝ≥0∞) < p i x}.indicator (p i) x ∂Q = ENNReal.ofReal η := by
    rw [hη, ofReal_integral_eq_lintegral_ofReal hYint (.of_forall hY0)]
    refine lintegral_congr_ae ?_
    filter_upwards [hp] with x hx
    simp only [hY]
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun i _ => by
      split_ifs
      · exact hload00 i x
      · exact le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (R : ℝ≥0∞) < p i x ↔ (R : ℝ) < load0 i x := by
      rw [hx, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg R.coe_nonneg]
    by_cases h : (R : ℝ) < load0 i x
    · rw [Set.indicator_of_mem (show x ∈ {x | (R : ℝ≥0∞) < p i x} from hiff.2 h), ite_eq_left h, hx]
    · rw [Set.indicator_of_notMem (show x ∉ {x | (R : ℝ≥0∞) < p i x} from mt hiff.1 h),
        ite_eq_right h, ENNReal.ofReal_zero]
  have hT0 : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have hη0 : 0 ≤ η := integral_nonneg hY0
  calc
    _ ≤ ∑ a, (w a : ℝ≥0∞) * ENNReal.ofReal (E a) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_right (one a) _
    _ = ENNReal.ofReal (∑ a, (w a : ℝ) * E a) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (w a).coe_nonneg (hE0 a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_mul (w a).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (8 * ((m : ℝ) + 1) ^ 2 * (R * T + η)) := ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [hFsq, hsecond, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (mul_nonneg hR'.le hT0) hη0, ENNReal.ofReal_mul hR'.le,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end HDHC
