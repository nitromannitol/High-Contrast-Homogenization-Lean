module

public import HDHC.Defs.ThreeStart.Basic

/-!
# The mean price of a cube at one level, d = 3

Used.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.11: `𝔼 M_{U,L} ≤ (1 + C_* / L) G_U` for every cube of `L³` cells, `C_* = (2KU)^c`. For `U ≤
(2K)^{C₀}` the constant is a power of `2K`. -/
def CubeMeanOneLevel.Stmt : Prop :=
  ∀ s : WalkConst, ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ (z₀ : Fin 3 → ℤ) (L : ℕ), 1 ≤ L → ∀ p q : Vec 3,
        ∫⁻ x, ENNReal.ofReal
            (cubePrice (fun z => physMap U (E.field x z)) (cubeCells z₀ L) (p, q)) ∂E.law ≤
          ENNReal.ofReal ((1 + (2 * K * U) ^ c * (L : ℝ) ^ (-1 : ℝ)) * meanForm T Km p q)

end HDHC
