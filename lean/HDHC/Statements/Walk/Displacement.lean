module

public import HDHC.Defs.Walk.Environment

/-!
# The displacement identity
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (5.12): `[𝔼_x |f(X_N) - f(x)|²]_m = 2 t e_t`, for the walk and for the reversed walk with the
same `e_t`. It is an exact identity, no term is lost for the discrete chain. -/
def Displacement.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (t : ℝ), 1 ≤ t →
      ∀ E' ∈ ({E, E.transpose} : Set (WalkEnv d n S)),
        ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
            (E'.walk t x).lresolvent (fun y => ENNReal.ofReal
              ((vecDot p y.point - vecDot p (Contact.point (0, a))) ^ 2)) (0, a) ∂E.law =
          ENNReal.ofReal (2 * t) * E.slopeEnergy p t

end HDHC
