module

public import HDHC.Defs.Compact.Cutoff
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of means in the sample

The means of the fields, the functions `φ` and the skew potentials `σ` of the terms of the chain are
measurable in the sample.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A mean of a jointly measurable field is jointly measurable. -/
theorem measurable_kernelMean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {χ : Vec d → ℝ}
    (hχ : Measurable χ) (L : Mat d) {g : Ω → Vec d → V} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun x => kernelMean χ L (g x)) := by
  have hM : Measurable fun w : Vec d => L⁻¹ *ᵥ w :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have h1 : Measurable fun q : (Ω × Vec d) × Vec d =>
      (L.det⁻¹ * χ (L⁻¹ *ᵥ (q.1.2 - q.2))) • g q.1.1 q.2 := by
    refine Measurable.smul ?_ (hg.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hχ.comp (hM.comp (measurable_fst.snd.sub measurable_snd))).const_mul _
  exact (h1.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurable_optMean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {χ : Vec d → ℝ}
    (hχ : Measurable χ) (o : Option (Mat d)) {g : Ω → Vec d → V}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun x => optMean χ o (g x)) := by
  cases o with
  | none => exact hg
  | some L => exact measurable_kernelMean hχ L hg

theorem measurable_meanDiff {χ : Vec d → ℝ} (hχ : Measurable χ) (o : Option (Mat d)) (L' : Mat d)
    {g : Ω → Vec d → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun x => meanDiff χ o L' (g x)) :=
  (measurable_optMean hχ o hg).sub (measurable_kernelMean hχ L' (measurable_optMean hχ o hg))

theorem measurable_driftField {χ : Vec d → ℝ} (hχ : Measurable χ) (o : Option (Mat d))
    (K' : Mat d) {F J : Ω → Vec d → Vec d} (hF : Measurable (Function.uncurry F))
    (hJ : Measurable (Function.uncurry J)) :
    Measurable (Function.uncurry fun x => driftField χ o K' (F x) (J x)) := by
  have hM : Measurable fun w : Vec d => K' *ᵥ w :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  exact measurable_optMean hχ o (g := fun x y => J x y - K' *ᵥ F x y) (hJ.sub (hM.comp hF))

theorem measurable_skewPotential {χ : Vec d → ℝ} (hχ : Measurable χ) (L' : Mat d)
    {D : Ω → Vec d → Vec d} (hD : Measurable (Function.uncurry D)) (y₀ : Vec d) (i j : Fin d) :
    Measurable fun x => skewPotential χ L' (D x) y₀ i j := by
  have hM : Measurable fun w : Vec d => L'⁻¹ *ᵥ w :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hsm : Measurable fun q : (Ω × Vec d) × ℝ => q.2 • q.1.2 :=
    measurable_snd.smul measurable_fst.snd
  have hDi : ∀ i, Measurable fun q : (Ω × Vec d) × ℝ => D q.1.1 (y₀ - q.2 • q.1.2) i := fun i =>
    (measurable_pi_apply i).comp (hD.comp (measurable_fst.fst.prodMk (measurable_const.sub hsm)))
  have hyi : ∀ i, Measurable fun q : (Ω × Vec d) × ℝ => q.1.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_fst.snd
  have h2 : Measurable fun q : Ω × Vec d => ∫ s in (0 : ℝ)..1,
      (q.2 j * D q.1 (y₀ - s • q.2) i - q.2 i * D q.1 (y₀ - s • q.2) j) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ((((hyi j).mul (hDi i)).sub ((hyi i).mul (hDi j))).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Ioc 0 1))).measurable
  have h3 : Measurable fun q : Ω × Vec d => (L'.det⁻¹ * χ (L'⁻¹ *ᵥ q.2)) *
      ∫ s in (0 : ℝ)..1, (q.2 j * D q.1 (y₀ - s • q.2) i - q.2 i * D q.1 (y₀ - s • q.2) j) :=
    ((hχ.comp (hM.comp measurable_snd)).const_mul _).mul h2
  exact (h3.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

/-- The potential of a random voltage is measurable at every point. -/
theorem measurable_potential (a : Vec d) {v : Ω → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (y₀ : Vec d) :
    Measurable fun x => potential a (v x) y₀ := by
  unfold potential interp cornerInterp areaMean cellVolt
  fun_prop

/-- A field that is continuous for every sample and measurable at every point is jointly
measurable. -/
theorem measurable_uncurry_of_continuous {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {g : Ω → Vec d → V} (hg : ∀ x, Continuous (g x))
    (hm : ∀ y, Measurable fun x => g x y) : Measurable (Function.uncurry g) :=
  ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun y x => g x y)
    (fun x => hg x) fun y => (hm y).stronglyMeasurable).measurable).comp measurable_swap

end TrialLoad

end HDHC
