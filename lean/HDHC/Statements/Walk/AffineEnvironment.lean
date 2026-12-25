module

public import HDHC.Defs.Walk.Environment

/-!
# The massive voltage in an environment
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (5.11): `φ_t` is measurable, stationary and bounded; `u_t` has stationary differences; the mean
of `φ_t` is zero; all moments of the energy are finite, with a polynomial bound; and `|p|² ≤ (2K)^c
U e_t`. -/
def AffineEnvironment.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d → ∃ (c : ℝ) (cq : ℝ → ℝ),
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (t : ℝ), 1 ≤ t →
      (∀ y, Measurable fun x => E.corr p t x y) ∧ IsStationaryFun E.law (E.corr p t) ∧
      HasStationaryDiff E.law (E.volt p t) ∧
      (∃ b, ∀ᵐ x ∂E.law, ∀ y, |E.corr p t x y| ≤ b) ∧
      Integrable (fun x => faceSum 0 fun y => E.mass x y * E.corr p t x y) E.law ∧
      E.meanVal (E.corr p t) = 0 ∧ E.slopeEnergy p t < ∞ ∧
      ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ c * U) * E.slopeEnergy p t ∧
      ∀ q : ℝ, 1 ≤ q →
        lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law +
            lqNorm q (fun x => ENNReal.ofReal
              (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law ≤
          ENNReal.ofReal ((2 * K) ^ cq q * t ^ 2 * vecNormSq p)

end HDHC
