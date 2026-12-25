module

public import HDHC.Defs.Compact.Level

/-!
# Norms of finite sums, moments of the weights of a level

Helpers for `FlatPriceMoments.Stmt` and `PreliminaryMoments.Stmt`: the triangle inequality for
`lqNorm`, constants as powers of `2K`, and the moments of a power of the weight of any cell.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.LocalMin

section Norm

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {q : ℝ}

theorem lqNorm_mono_ae (hq : 0 ≤ q) {f g : Ω → ℝ≥0∞} (h : ∀ᵐ x ∂Q, f x ≤ g x) :
    lqNorm q f Q ≤ lqNorm q g Q := by
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun x hx => ?_)) (by positivity)
  exact ENNReal.rpow_le_rpow hx hq

theorem lqNorm_const_mul (hq : 0 < q) {c : ℝ≥0∞} (hc : c ≠ ∞) (f : Ω → ℝ≥0∞) :
    lqNorm q (fun x => c * f x) Q = c * lqNorm q f Q := by
  simp only [lqNorm, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem lqNorm_sum_le (hq : 1 ≤ q) (s : Finset ι) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    lqNorm q (fun x => ∑ i ∈ s, f i x) Q ≤ ∑ i ∈ s, lqNorm q (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hq0 : 0 < q := by linarith
    simp [lqNorm, ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine le_trans ?_ (add_le_add le_rfl (ih hfs))
    exact ENNReal.lintegral_Lp_add_le hfi.aemeasurable
      (Finset.measurable_sum s hfs).aemeasurable hq

end Norm

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {𝔟 : CompactBase} {K : ℝ} {V : CellEnv d S}

theorem measurable_weight_at (hV : IsCellEnv 𝔟 K V) (z : Fin d → ℤ) (a : ℝ) :
    Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x z) ^ a) :=
  ((hV.measurable_weight.comp (measurable_pi_apply z)).pow_const a).ennreal_ofReal

/-- The moments of a power of the weight of any cell, by stationarity. -/
theorem lqNorm_weight_le (hV : IsCellEnv 𝔟 K V) (hK : 1 ≤ K) {a q : ℝ} (ha : 1 ≤ a) (hq : 1 ≤ q)
    (z : Fin d → ℤ) :
    lqNorm q (fun x => ENNReal.ofReal (V.weight (x z) ^ a)) V.law ≤
      ENNReal.ofReal ((2 * K) ^ max (𝔟.moment (a * q)) 0) := by
  have hq0 : 0 < q := by linarith
  have haq : 1 ≤ a * q := one_le_mul_of_one_le_of_one_le ha hq
  have hm : Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x 0)) ^ (a * q) :=
    ((hV.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal).pow_const _
  have hshift : Measurable (shiftSample (S := S) z) :=
    Measurable.of_eval fun w => measurable_pi_apply (w + z)
  have h1 : ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ a) ^ q ∂V.law =
      ∫⁻ x, ENNReal.ofReal (V.weight (x 0)) ^ (a * q) ∂V.law := by
    conv_rhs => rw [← hV.stationary z, lintegral_map hm hshift]
    refine lintegral_congr_ae (hV.one_le_weight.mono fun x hx => ?_)
    have h0 : 0 < V.weight (x z) := zero_lt_one.trans_le (hx z)
    simp only [shiftSample, zero_add]
    rw [← ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.rpow_mul]
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2 := hV.moment (a * q) haq
  rw [← h1] at h2
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
  have h3 : (0 : ℝ) ≤ (2 * K) ^ 𝔟.moment (a * q) := Real.rpow_nonneg (by linarith) _
  rw [ENNReal.ofReal_rpow_of_nonneg h3 (by positivity), ← Real.rpow_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K ?_)
  rw [mul_one_div, div_le_iff₀ hq0]
  exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hq)

end HDHC.LocalMin
