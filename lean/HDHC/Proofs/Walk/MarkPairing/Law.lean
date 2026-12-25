module

public import HDHC.Defs.Walk.Chain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expectations along a recorded path with the law of one lifetime

Helpers for node (6.6)-pair. A map from the seeds to the paths whose fibres have the path weights
turns integrals over the seed into expectations over the walk. -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

variable {ι V : Type*} [Countable ι] [Countable V] {Ξ : Type*} [MeasurableSpace Ξ]

theorem lintegral_path_law (W : KilledWalk ι V) (y : V) {ν : Measure Ξ}
    {f : Ξ → List (WalkStep ι V)} (hf : ∀ l, MeasurableSet (f ⁻¹' {l}))
    (hlaw : ∀ l, ν (f ⁻¹' {l}) = W.pathWeight y l) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    ∫⁻ ξ, Φ (f ξ) ∂ν = W.lexpect y Φ := by
  classical
  have h1 : ∀ ξ, Φ (f ξ) = ∑' l, (f ⁻¹' {l}).indicator (fun _ => Φ l) ξ := fun ξ => by
    rw [tsum_eq_single (f ξ)]
    · exact (Set.indicator_of_mem (s := f ⁻¹' {f ξ}) (a := ξ) rfl fun _ => Φ (f ξ)).symm
    · intro l hl
      exact Set.indicator_of_notMem (s := f ⁻¹' {l}) (a := ξ) (fun e => hl (Eq.symm e)) _
  rw [lintegral_congr h1, lintegral_tsum fun l => (measurable_const.indicator (hf l)).aemeasurable]
  refine tsum_congr fun l => ?_
  rw [lintegral_indicator_const (hf l), hlaw, mul_comm]

theorem integral_path_law (W : KilledWalk ι V) (y : V) {ν : Measure Ξ} [IsFiniteMeasure ν]
    {f : Ξ → List (WalkStep ι V)} (hf : ∀ l, MeasurableSet (f ⁻¹' {l}))
    (hlaw : ∀ l, ν (f ⁻¹' {l}) = W.pathWeight y l) {Z : List (WalkStep ι V) → ℝ}
    (hZ : W.Integrable y Z) : ∫ ξ, Z (f ξ) ∂ν = W.expect y Z := by
  classical
  have h1 : ∀ ξ, Z (f ξ) = ∑' l, (f ⁻¹' {l}).indicator (fun _ => Z l) ξ := fun ξ => by
    rw [tsum_eq_single (f ξ)]
    · exact (Set.indicator_of_mem (s := f ⁻¹' {f ξ}) (a := ξ) rfl fun _ => Z (f ξ)).symm
    · intro l hl
      exact Set.indicator_of_notMem (s := f ⁻¹' {l}) (a := ξ) (fun e => hl (Eq.symm e)) _
  have h2 : ∑' l, ∫⁻ ξ, ‖(f ⁻¹' {l}).indicator (fun _ => Z l) ξ‖ₑ ∂ν ≠ ∞ := by
    have h3 : ∀ l, ∫⁻ ξ, ‖(f ⁻¹' {l}).indicator (fun _ => Z l) ξ‖ₑ ∂ν =
        W.pathWeight y l * ENNReal.ofReal |Z l| := fun l => by
      have h4 : ∀ ξ, ‖(f ⁻¹' {l}).indicator (fun _ => Z l) ξ‖ₑ =
          (f ⁻¹' {l}).indicator (fun _ => ENNReal.ofReal |Z l|) ξ := fun ξ => by
        rw [enorm_indicator_eq_indicator_enorm, Real.enorm_eq_ofReal_abs]
      rw [lintegral_congr h4, lintegral_indicator_const (hf l), hlaw, mul_comm]
    rw [tsum_congr h3]
    exact hZ.ne
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_tsum
    (fun l => (stronglyMeasurable_const.indicator (hf l)).aestronglyMeasurable) h2]
  refine tsum_congr fun l => ?_
  rw [integral_indicator_const _ (hf l), measureReal_def, hlaw, smul_eq_mul]

end HDHC.W8
