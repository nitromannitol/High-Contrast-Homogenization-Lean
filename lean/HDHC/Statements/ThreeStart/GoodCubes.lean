module

public import HDHC.Defs.ThreeStart.Basic

/-!
# Good cubes
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.6: for a cube of side `m²` the bound `M ≤ (1 + C₁ m^{-4/5}) G_U`, `C₁ = (2KU)^c`, fails with
probability at most `(2K)^{c_q} U^q m^{-7q/10}`, for every even `q`. The exponent `c` is chosen
before `q`. By `IsGoodCube.transpose` the event serves both orientations. -/
def GoodCubes.Stmt : Prop :=
  ∀ s : WalkConst, ∃ c : ℝ, ∀ q : ℕ, Even q → ∃ cq : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ (z₀ : Fin 3 → ℤ) (m : ℕ), 1 ≤ m →
        E.law {x | ¬ IsGoodCube U ((2 * K * U) ^ c * (m : ℝ) ^ (-(4 / 5) : ℝ)) (E.field x) T Km
            (cubeCells z₀ (m ^ 2))} ≤
          ENNReal.ofReal ((2 * K) ^ cq * U ^ q * (m : ℝ) ^ (-(7 * q / 10) : ℝ))

end HDHC
