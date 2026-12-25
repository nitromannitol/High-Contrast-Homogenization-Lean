module

public import Mathlib.Probability.Kernel.Representation

/-!
# Sampling a countable set with given weights

Helper for `WalkRecord`: one function of the weights and a uniform number, jointly measurable, that
draws from every family of weights of sum one.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace WalkRecord

theorem exists_sampler (α : Type*) [Countable α] [Nonempty α] :
    ∃ f : (α → ℝ≥0∞) → unitInterval → α,
      (∀ a, MeasurableSet {q : (α → ℝ≥0∞) × unitInterval | f q.1 q.2 = a}) ∧
      ∀ p : α → ℝ≥0∞, ∑' a, p a = 1 → ∀ a, volume {u | f p u = a} = p a := by
  classical
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let μ : (α → ℝ≥0∞) → Measure α := fun p =>
    if ∑' a, p a = 1 then Measure.sum (fun a => p a • Measure.dirac a) else Measure.dirac a₀
  have hμ : Measurable μ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : (fun p => μ p s) = fun p : α → ℝ≥0∞ =>
        if ∑' a, p a = 1 then ∑' a, p a * Measure.dirac a s else Measure.dirac a₀ s := by
      funext p
      simp only [μ]
      split_ifs
      · rw [Measure.sum_apply _ hs]
        rfl
      · rfl
    rw [h]
    refine Measurable.ite ?_ (Measurable.tsum fun a =>
      (measurable_pi_apply a).mul_const _) measurable_const
    exact (Measurable.tsum fun a => measurable_pi_apply a)
      (measurableSet_singleton (1 : ℝ≥0∞))
  let κ : Kernel (α → ℝ≥0∞) α := ⟨μ, hμ⟩
  have hsum : ∀ (p : α → ℝ≥0∞) (s : Set α),
      Measure.sum (fun a => p a • Measure.dirac a) s = ∑' a, s.indicator p a := by
    intro p s
    rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ s <;> simp [ha]
  have : IsMarkovKernel κ := ⟨fun p => ⟨by
    change μ p Set.univ = 1
    simp only [μ]
    split_ifs with h
    · rw [hsum, Set.indicator_univ, h]
    · simp⟩⟩
  obtain ⟨f, hf, hlaw⟩ := κ.exists_measurable_map_eq_unitInterval
  refine ⟨f, fun a => hf (measurableSet_singleton a), fun p hp a => ?_⟩
  have h := congrArg (fun m : Measure α => m {a}) (hlaw p)
  have hfp : Measurable (f p) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hfp (measurableSet_singleton a)] at h
  refine h.trans ?_
  change μ p {a} = p a
  simp only [μ, ite_eq_left hp, hsum]
  rw [tsum_eq_single a fun b hb => by simp [hb]]
  simp

end WalkRecord

end HDHC
