module

public import HDHC.Defs.Compact.Decay

/-!
# The decay of a voltage from the abstract iteration

Helpers of the target `EarlierDecay.Stmt`: the conclusions of (6.14)-abs give `IsDecayVoltage`, and
the constants of `IsDecayVoltage` can be enlarged.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.K13

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {p : Vec d}
  {K U T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ} {u : Sample d S → Contact d n → ℝ}

/-- The limit voltage of the iteration with the exponent `σ > a` has the decay of DEC. -/
theorem isDecayVoltage_of_limit {σ c c₄ : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (haσ : a < σ)
    (hu : IsIterationLimit E K U σ T₀ p c cw δ₁ c₄ u) :
    IsDecayVoltage E K U T₀ a (max 2 (max c c₄)) δ₁ cw p u := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have hKU : (1 : ℝ) ≤ 2 * K * U := by nlinarith
  have h3 : (3 : ℝ) ≤ (2 * K) ^ max 2 (max c c₄) := by
    calc (3 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hcc : (2 * K) ^ c ≤ (2 * K) ^ max 2 (max c c₄) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have h4 : (2 * K * U) ^ c₄ ≤ (2 * K * U) ^ max 2 (max c c₄) :=
    Real.rpow_le_rpow_of_exponent_le hKU ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hu.isSolution, hu.energy_lt_top, fun j => (hu.energy_le j).trans ?_,
    fun j => (hu.decay j).trans ?_, hu.slope_le.trans ?_,
    fun a' r δ k h1 h2 => hu.weighted a' r δ k h1 (h2.trans haσ),
    fun h0 => (hu.higher h0).trans ?_⟩
  · gcongr
    simpa using ENNReal.ofReal_le_ofReal h3
  · gcongr
    have h5 : (2 : ℝ) ^ (-(σ * j)) ≤ 2 ^ (-(a * j)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_mul_of_nonneg_right haσ.le (Nat.cast_nonneg j)))
    have h6 : (0 : ℝ) < 2 ^ (-(a * j)) := by positivity
    nlinarith
  · gcongr
  · exact ENNReal.ofReal_le_ofReal h4

/-- The constants of `IsDecayVoltage` can be enlarged and the higher exponent decreased. -/
theorem isDecayVoltage_mono [IsProbabilityMeasure E.law]
    (h : IsDecayVoltage E K U T₀ a C₀ δ₁ cw p u) (hK : 1 ≤ K) (hU : 1 ≤ U) {C' δ' : ℝ}
    {cw' : ℝ → ℝ → ℕ → ℝ → ℝ} (hC0 : 0 ≤ C₀) (hC : C₀ + 1 ≤ C') (hδ : 0 < δ') (hδ' : δ' ≤ δ₁)
    (hcw : ∀ a' r k δ, cw a' r k δ ≤ cw' a' r k δ) :
    IsDecayVoltage E K U T₀ a C' δ' cw' p u := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hKU : (2 : ℝ) ≤ 2 * K * U := by nlinarith
  have hU0 : 0 ≤ U := by linarith
  have hcc : (2 * K) ^ C₀ ≤ (2 * K) ^ C' := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have hww : ∀ a' r k δ, (2 * K) ^ cw a' r k δ ≤ (2 * K) ^ cw' a' r k δ := fun a' r k δ =>
    Real.rpow_le_rpow_of_exponent_le h2K (hcw a' r k δ)
  refine ⟨h.isSolution, h.energy_lt_top, fun j => (h.energy_le j).trans ?_,
    fun j => (h.decay j).trans ?_, h.slope_le.trans ?_, fun a' r δ k h1 h2 hr hδ0 => ?_,
    fun h0 => ?_⟩
  · gcongr
  · gcongr
  · gcongr
  · obtain ⟨hw1, hw2⟩ := h.weighted a' r δ k h1 h2 hr hδ0
    have hm : ENNReal.ofReal ((2 * K) ^ cw a' r k δ * U ^ δ) ≤
        ENNReal.ofReal ((2 * K) ^ cw' a' r k δ * U ^ δ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hww _ _ _ _) (Real.rpow_nonneg hU0 _))
    refine ⟨fun j => (hw1 j).trans ?_, hw2.trans (mul_le_mul_left hm _)⟩
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hww _ _ _ _) (Real.rpow_nonneg hU0 _)) (by positivity))) _
  · have h1 := h.higher h0
    set Z : Sample d S → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 (u x)) / E.meanEnergy u with hZ
    have hpt : ∀ x, Z x ^ (1 + δ') ≤ 1 + Z x ^ (1 + δ₁) := by
      intro x
      rcases le_total (Z x) 1 with hz | hz
      · exact (ENNReal.rpow_le_one hz (by linarith)).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hz (by linarith)).trans le_add_self
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    have h3 : 1 ≤ (2 * K * U) ^ C₀ := Real.one_le_rpow (by linarith) hC0
    have h4 : 1 + (2 * K * U) ^ C₀ ≤ (2 * K * U) ^ C' := by
      have h5 : (2 * K * U) ^ (C₀ + 1) ≤ (2 * K * U) ^ C' :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hC
      rw [Real.rpow_add (by linarith), Real.rpow_one] at h5
      nlinarith
    refine (add_le_add le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal h4

end HDHC.K13
