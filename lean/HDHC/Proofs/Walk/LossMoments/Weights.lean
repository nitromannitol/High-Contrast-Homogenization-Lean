module

public import HDHC.Defs.Walk.Environment
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Shifts of the sample and moments of the largest weight

Helpers of packet W7, used also by (5.11)-(6.17): the shift preserves the law of an environment, and
the maximum of a power of the weights over a finite set of cells has moments bounded by the number
of cells.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U : ℝ}

theorem measurable_shiftSample (a : Fin d → ℤ) :
    Measurable (shiftSample a : Sample d S → Sample d S) :=
  measurable_pi_iff.2 fun z => measurable_pi_apply (z + a)

/-- The shift preserves the law of an environment. -/
theorem measurePreserving_shift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) :
    MeasurePreserving (shiftSample a) E.law E.law :=
  ⟨measurable_shiftSample a, hE.stationary a⟩

theorem measurable_weights (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) :
    Measurable fun x => E.weights x z :=
  hE.measurable_weight.comp (measurable_pi_apply z)

/-- The moments of the weight of any cell. -/
theorem lintegral_weights_rpow_le (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {a : ℝ}
    (ha : 1 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ a ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH a) := by
  have h := hE.moment a ha
  have hm : Measurable fun x => ENNReal.ofReal (E.weights x 0) ^ a :=
    ((measurable_weights hE 0).ennreal_ofReal).pow_const a
  rw [← (measurePreserving_shift hE z).lintegral_comp hm] at h
  simpa [WalkEnv.weights, shiftSample] using h

theorem measurable_sup_weights (hE : E.IsEnvironment s K U) (A : Finset (Fin d → ℤ)) (a : ℝ) :
    Measurable fun x => A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert z A _ ih =>
    simp only [Finset.sup_insert]
    exact (((measurable_weights hE z).ennreal_ofReal).pow_const a).max ih

/-- The moment `r` of the maximum of the powers `a` of the weights over `A`. -/
theorem lintegral_sup_weights_rpow_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K)
    (A : Finset (Fin d → ℤ)) {a r : ℝ} (ha : 1 ≤ a) (hr : 1 ≤ r) :
    ∫⁻ x, (A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a) ^ r ∂E.law ≤
      ENNReal.ofReal (A.card * (2 * K) ^ max (s.cH (a * r)) 0) := by
  have h0 : (0 : ℝ) < r := lt_of_lt_of_le one_pos hr
  have har : 1 ≤ a * r := one_le_mul_of_one_le_of_one_le ha hr
  have hpt : ∀ x, (A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a) ^ r ≤
      ∑ z ∈ A, ENNReal.ofReal (E.weights x z) ^ (a * r) := by
    intro x
    rcases A.eq_empty_or_nonempty with hA | hA
    · simp [hA, ENNReal.zero_rpow_of_pos h0]
    obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup A hA
      fun z => ENNReal.ofReal (E.weights x z) ^ a
    rw [hsup, ← ENNReal.rpow_mul]
    exact Finset.single_le_sum (f := fun z => ENNReal.ofReal (E.weights x z) ^ (a * r))
      (fun _ _ => zero_le) hz
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum A fun z _ => ((measurable_weights hE z).ennreal_ofReal).pow_const _]
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hle : ∀ z ∈ A, ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ (a * r) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ max (s.cH (a * r)) 0) := fun z _ =>
    (lintegral_weights_rpow_le hE z har).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)))
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end HDHC.WalkW7
