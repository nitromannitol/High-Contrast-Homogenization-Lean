module

public import HDHC.Defs.Walk.Environment
public import HDHC.Proofs.Walk.StationaryParts.Faces

/-!
# Shifting the array and the start shifts the walk

Helpers of packet W7: the weight of a path from `y` in the shifted sample is the weight of the
shifted path from the shifted terminal. So `𝔼_y Φ` in the shifted sample is an expectation from the
shifted terminal. No property of the environment is used except that the mass commutes with the
shifts.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC.WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S}

/-- The shift of terminals as a bijection. -/
def shiftContactEquiv (a : Fin d → ℤ) : Contact d n ≃ Contact d n :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

theorem shiftContactEquiv_apply (a : Fin d → ℤ) (y : Contact d n) :
    shiftContactEquiv a y = shiftContact a y := rfl

theorem shiftContact_injective (a : Fin d → ℤ) :
    Function.Injective (shiftContact a : Contact d n → Contact d n) :=
  (shiftContactEquiv a).injective

theorem point_shiftContact (a : Fin d → ℤ) (y : Contact d n) :
    (shiftContact a y).point = y.point + intVec a := by
  funext i
  simp only [Contact.point, shiftContact, intVec, Pi.add_apply, Int.cast_add]
  ring

/-- The shift of the steps of a path. -/
def shiftStepEquiv (a : Fin d → ℤ) :
    WalkStep (Fin d → ℤ) (Contact d n) ≃ WalkStep (Fin d → ℤ) (Contact d n) :=
  (Equiv.optionCongr (Equiv.addRight a)).prodCongr (shiftContactEquiv a)

/-- The shift of paths. -/
def shiftPathEquiv (a : Fin d → ℤ) :
    List (WalkStep (Fin d → ℤ) (Contact d n)) ≃ List (WalkStep (Fin d → ℤ) (Contact d n)) :=
  Equiv.listEquivOfEquiv (shiftStepEquiv a)

theorem shiftPathEquiv_cons (a : Fin d → ℤ) (s : WalkStep (Fin d → ℤ) (Contact d n))
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    shiftPathEquiv a (s :: l) = shiftStepEquiv a s :: shiftPathEquiv a l := rfl

theorem endpoint_shiftPath (a : Fin d → ℤ) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    WalkPath.endpoint (shiftContact a y) (shiftPathEquiv a l) =
      shiftContact a (WalkPath.endpoint y l) := by
  induction l generalizing y with
  | nil => rfl
  | cons s l ih => exact ih s.2

theorem rate_shiftSample (a : Fin d → ℤ) (x : Sample d S) (c : Fin d → ℤ) (y z : Contact d n) :
    (globalNet (E.field (shiftSample a x))).rate c y z =
      (globalNet (E.field x)).rate (c + a) (shiftContact a y) (shiftContact a z) := by
  simp only [globalNet, ← shiftContact_glue, (shiftContact_injective a).eq_iff]
  rfl

theorem totalRate_shiftSample (a : Fin d → ℤ) (x : Sample d S) (y : Contact d n) :
    (globalNet (E.field (shiftSample a x))).totalRate y =
      (globalNet (E.field x)).totalRate (shiftContact a y) := by
  unfold RateNetwork.totalRate
  rw [← ((Equiv.addRight a).prodCongr (shiftContactEquiv a)).tsum_eq
    (fun e : (Fin d → ℤ) × Contact d n =>
      ((globalNet (E.field x)).rate e.1 (shiftContact a y) e.2 : ℝ≥0∞))]
  exact tsum_congr fun e => by rw [rate_shiftSample]; rfl

variable (hm : ∀ a x y, E.mass (shiftSample a x) y = E.mass x (shiftContact a y))
include hm

theorem stepWeight_shiftSample (t : ℝ) (a : Fin d → ℤ) (x : Sample d S) (y : Contact d n)
    (s : WalkStep (Fin d → ℤ) (Contact d n)) :
    (E.walk t (shiftSample a x)).stepWeight y s =
      (E.walk t x).stepWeight (shiftContact a y) (shiftStepEquiv a s) := by
  classical
  obtain ⟨_ | c, z⟩ := s
  · have h1 : shiftStepEquiv a ((none, z) : WalkStep (Fin d → ℤ) (Contact d n)) =
        (none, shiftContact a z) := rfl
    rw [h1]
    have h2 : 1 - (globalNet (E.field (shiftSample a x))).totalRate y /
          ENNReal.ofReal (2 * E.rateBound * E.mass (shiftSample a x) y) =
        1 - (globalNet (E.field x)).totalRate (shiftContact a y) /
          ENNReal.ofReal (2 * E.rateBound * E.mass x (shiftContact a y)) := by
      rw [totalRate_shiftSample, hm]
    simp only [KilledWalk.stepWeight, (shiftContact_injective a).eq_iff]
    split_ifs
    · exact h2
    · rfl
  · change ((globalNet (E.field (shiftSample a x))).rate c y z : ℝ≥0∞) /
          ENNReal.ofReal (2 * E.rateBound * E.mass (shiftSample a x) y) =
        ((globalNet (E.field x)).rate (c + a) (shiftContact a y) (shiftContact a z) : ℝ≥0∞) /
          ENNReal.ofReal (2 * E.rateBound * E.mass x (shiftContact a y))
    rw [rate_shiftSample, hm]

theorem pathWeight_shiftSample (t : ℝ) (a : Fin d → ℤ) (x : Sample d S) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    (E.walk t (shiftSample a x)).pathWeight y l =
      (E.walk t x).pathWeight (shiftContact a y) (shiftPathEquiv a l) := by
  induction l generalizing y with
  | nil => rfl
  | cons s l ih =>
    rw [shiftPathEquiv_cons, KilledWalk.pathWeight, KilledWalk.pathWeight,
      stepWeight_shiftSample hm, ih]
    rfl

/-- The expectation of a function of the path in the shifted sample. -/
theorem expect_shiftSample (t : ℝ) (a : Fin d → ℤ) (x : Sample d S) (y : Contact d n)
    (Φ : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ) :
    (E.walk t (shiftSample a x)).expect y (fun l => Φ (shiftPathEquiv a l)) =
      (E.walk t x).expect (shiftContact a y) Φ := by
  unfold KilledWalk.expect
  rw [← (shiftPathEquiv a).tsum_eq
    (fun l => ((E.walk t x).pathWeight (shiftContact a y) l).toReal * Φ l)]
  exact tsum_congr fun l => by rw [pathWeight_shiftSample hm]

end HDHC.WalkW7
