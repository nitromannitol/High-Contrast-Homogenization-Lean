module

public import HDHC.Defs.ThreeStart.Basic

/-!
# Strict gain for the flux minus the effective response, d = 3
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.8: `𝔼 |Σ_z θ_z F_{C_z}(u)|² ≤ C_* r^{-21/20} 𝒟(u)`, `C_* = (2KU)^c`, for regular weights at
side `r`. The exponent is below `-1`, and `c` does not depend on `r`. The other orientation is the
statement for `E.transpose`. -/
def StrictGain.Stmt : Prop :=
  ∀ (s : WalkConst) (C₀ : ℝ), 1 ≤ C₀ → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ p u, E.IsSolution U p u →
      ∀ (r : ℝ) (θ : (Fin 3 → ℤ) → ℝ), 1 ≤ r → IsRegularWeight C₀ r θ →
        ∫⁻ x, ENNReal.ofReal (vecNormSq
            (∑' z, θ z • fluxDefect U (T + Km) (E.field x z) (cellVolt (u x) z))) ∂E.law ≤
          ENNReal.ofReal ((2 * K * U) ^ c * r ^ (-(21 / 20) : ℝ)) * E.meanEnergy u

end HDHC
