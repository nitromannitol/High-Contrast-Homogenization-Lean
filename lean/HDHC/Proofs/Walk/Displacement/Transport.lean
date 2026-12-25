module

public import HDHC.Proofs.Walk.AffineEnvironment.Shift
public import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# Mass transport in a stationary environment

Helpers of packet W7: for a nonnegative kernel that commutes with the shifts, the mean of what
leaves a place of `C_0` for all cells is the mean of what arrives there from all cells; and the
expectations of the walk in the shifted sample.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem lintegral_comp_shift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) {f : Sample d S → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f (shiftSample a x) ∂E.law = ∫⁻ x, f x ∂E.law :=
  (measurePreserving_shift hE a).lintegral_comp hf

/-- The mass transport principle. -/
theorem tsum_lintegral_transport (hE : E.IsEnvironment s K U) {ι κ : Type*}
    (F : (Fin d → ℤ) × ι → (Fin d → ℤ) × κ → Sample d S → ℝ≥0∞)
    (hm : ∀ y y', Measurable (F y y'))
    (hs : ∀ a y y', ∀ᵐ x ∂E.law,
      F y y' (shiftSample a x) = F (y.1 + a, y.2) (y'.1 + a, y'.2) x) (i : ι) (k : κ) :
    ∑' z, ∫⁻ x, F (0, i) (z, k) x ∂E.law = ∑' z, ∫⁻ x, F (z, i) (0, k) x ∂E.law := by
  have h : ∀ z, ∫⁻ x, F (0, i) (z, k) x ∂E.law = ∫⁻ x, F (-z, i) (0, k) x ∂E.law := by
    intro z
    rw [← lintegral_comp_shift hE (-z) (hm _ _)]
    refine lintegral_congr_ae ((hs (-z) (0, i) (z, k)).mono fun x hx => ?_)
    simp only [hx, zero_add, add_neg_cancel]
  rw [tsum_congr h]
  exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun z => ∫⁻ x, F (z, i) (0, k) x ∂E.law

variable (hm : ∀ a x y, E.mass (shiftSample a x) y = E.mass x (shiftContact a y))
include hm

/-- The expectation in `[0, ∞]` of a function of the path in the shifted sample. -/
theorem lexpect_shiftSample (t : ℝ) (a : Fin d → ℤ) (x : Sample d S) (y : Contact d n)
    (Φ : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞) :
    (E.walk t (shiftSample a x)).lexpect y (fun l => Φ (shiftPathEquiv a l)) =
      (E.walk t x).lexpect (shiftContact a y) Φ := by
  unfold KilledWalk.lexpect
  rw [← (shiftPathEquiv a).tsum_eq
    (fun l => (E.walk t x).pathWeight (shiftContact a y) l * Φ l)]
  exact tsum_congr fun l => by rw [pathWeight_shiftSample hm]

/-- The expectation of a function of the end point in the shifted sample. -/
theorem lresolvent_shiftSample (t : ℝ) (a : Fin d → ℤ) (x : Sample d S) (y : Contact d n)
    (g : Contact d n → ℝ≥0∞) :
    (E.walk t (shiftSample a x)).lresolvent (fun z => g (shiftContact a z)) y =
      (E.walk t x).lresolvent g (shiftContact a y) := by
  unfold KilledWalk.lresolvent
  rw [← lexpect_shiftSample hm]
  refine congrArg _ (funext fun l => ?_)
  rw [endpoint_shiftPath]

end HDHC.WalkW7
