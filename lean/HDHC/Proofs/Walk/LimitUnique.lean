module

public import HDHC.Defs.Walk.Iteration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Uniqueness of the limit voltage

The limit of the massive voltages along `T_j = 2^j T₀` is unique up to a random constant, by the
convergence in mean square only. So `LimitVoltage` need not repeat the uniqueness clause of
`IterationLimit`. For different first times or masses use `StationaryCancellation`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HDHC

/-- Two limit voltages for the same slope and first time differ by a random constant, whatever the
constants in the two bounds are. The measurability of the massive voltages is part of
`AffineEnvironment`. -/
theorem IsIterationLimit.unique {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S}
    {K U σ T₀ c δ₁ c₄ K' U' σ' c' δ₁' c₄' : ℝ} {p : Vec d} {cw cw' : ℝ → ℝ → ℕ → ℝ → ℝ}
    {u u' : Sample d S → Contact d n → ℝ}
    (hv : ∀ j y, Measurable fun x => E.volt p (dyadicTime T₀ j) x y)
    (h : IsIterationLimit E K U σ T₀ p c cw δ₁ c₄ u)
    (h' : IsIterationLimit E K' U' σ' T₀ p c' cw' δ₁' c₄' u') :
    ∀ᵐ x ∂E.law, ∀ y y', u' x y - u' x y' = u x y - u x y' := by
  refine ae_all_iff.2 fun y => ae_all_iff.2 fun y' => ?_
  set v : ℕ → Sample d S → ℝ := fun j x =>
    E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' with hvdef
  have hvm : ∀ j, Measurable (v j) := fun j => (hv j y).sub (hv j y')
  have hm : Measurable fun x => u x y - u x y' := (h.measurable y).sub (h.measurable y')
  have hm' : Measurable fun x => u' x y - u' x y' := (h'.measurable y).sub (h'.measurable y')
  have hle : ∀ j, ∫⁻ x, ENNReal.ofReal (((u' x y - u' x y') - (u x y - u x y')) ^ 2) ∂E.law ≤
      2 * ∫⁻ x, ENNReal.ofReal ((v j x - (u x y - u x y')) ^ 2) ∂E.law +
        2 * ∫⁻ x, ENNReal.ofReal ((v j x - (u' x y - u' x y')) ^ 2) ∂E.law := fun j => by
    have m1 : Measurable fun x => ENNReal.ofReal ((v j x - (u x y - u x y')) ^ 2) :=
      (((hvm j).sub hm).pow_const 2).ennreal_ofReal
    have m2 : Measurable fun x => ENNReal.ofReal ((v j x - (u' x y - u' x y')) ^ 2) :=
      (((hvm j).sub hm').pow_const 2).ennreal_ofReal
    rw [← lintegral_const_mul _ m1, ← lintegral_const_mul _ m2,
      ← lintegral_add_left (m1.const_mul 2)]
    refine lintegral_mono fun x => ?_
    rw [← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((v j x - (u x y - u x y')) + (v j x - (u' x y - u' x y')))]
  have hlim : Tendsto (fun j =>
      2 * ∫⁻ x, ENNReal.ofReal ((v j x - (u x y - u x y')) ^ 2) ∂E.law +
        2 * ∫⁻ x, ENNReal.ofReal ((v j x - (u' x y - u' x y')) ^ 2) ∂E.law) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (h.tendsto y y') (Or.inr (by simp))).add
      (ENNReal.Tendsto.const_mul (h'.tendsto y y') (Or.inr (by simp)))
  have h0 := le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hm2 : Measurable fun x =>
      ENNReal.ofReal (((u' x y - u' x y') - (u x y - u x y')) ^ 2) :=
    ((hm'.sub hm).pow_const 2).ennreal_ofReal
  rw [lintegral_eq_zero_iff hm2] at h0
  filter_upwards [h0] with x hx
  have h1 := ENNReal.ofReal_eq_zero.1 hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

end HDHC
