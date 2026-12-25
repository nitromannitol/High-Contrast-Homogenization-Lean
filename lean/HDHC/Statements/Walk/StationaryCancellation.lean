module

public import HDHC.Defs.Walk.Pairs

/-!
# Stationary cancellation
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.19): the mean pairing of two stationary pairs is `p_X · q_Y + q_X · p_Y`; the slope is the
mean of `g_C(u)`; and two solutions with the same slope have the same differences. -/
def StationaryCancellation.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      (∀ (p p' : Vec d) (u u' : Sample d S → Contact d n → ℝ)
        (h h' : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsStationaryPair E.law p u h → IsStationaryPair E.law p' u' h' →
        ∫ x, cellSlope (cellVolt (u x) 0) ∂E.law = p ∧
        Integrable (fun x =>
          pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt (u' x) 0) (h' x 0)) E.law ∧
        ∫ x, pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt (u' x) 0) (h' x 0) ∂E.law =
          vecDot p (∫ x, cellMoment (h' x 0) ∂E.law) +
            vecDot (∫ x, cellMoment (h x 0) ∂E.law) p') ∧
      ∀ p u u', E.IsSolution U p u → E.IsSolution U p u' →
        ∀ᵐ x ∂E.law, ∀ y y', u x y - u x y' = u' x y - u' x y'

end HDHC
