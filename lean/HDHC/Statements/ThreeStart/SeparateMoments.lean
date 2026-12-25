module

public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.Walk.Iteration

/-!
# Separating gradient and current, d = 3
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.9: the bound of `StrictGain` for the slopes and for the currents separately; and with a
power of the weights near `C_0` inserted, with the exponent `26/25`. Since `θ` may be anywhere,
this is the weight of any cell, uniformly. -/
def SeparateMoments.Stmt : Prop :=
  ∀ (s : WalkConst) (C₀ : ℝ), 1 ≤ C₀ →
    (∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ p u, E.IsSolution U p u →
      ∀ (r : ℝ) (θ : (Fin 3 → ℤ) → ℝ), 1 ≤ r → IsRegularWeight C₀ r θ →
        ∫⁻ x, ENNReal.ofReal (E.momentError U (T + Km) p u θ x) ∂E.law ≤
          ENNReal.ofReal ((2 * K * U) ^ c * r ^ (-(21 / 20) : ℝ)) * E.meanEnergy u) ∧
    ∀ (b : ℝ) (k : ℕ), 0 ≤ b → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ p u, E.IsSolution U p u →
      ∀ (r : ℝ) (θ : (Fin 3 → ℤ) → ℝ), 1 ≤ r → IsRegularWeight C₀ r θ →
        ∫⁻ x, E.nearWeight k x ^ b * ENNReal.ofReal (E.momentError U (T + Km) p u θ x) ∂E.law ≤
          ENNReal.ofReal ((2 * K * U) ^ c * r ^ (-(26 / 25) : ℝ)) * E.meanEnergy u

end HDHC
