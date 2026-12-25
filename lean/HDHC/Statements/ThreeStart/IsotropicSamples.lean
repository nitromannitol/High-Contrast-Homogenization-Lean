module

public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.Walk.Iteration

/-!
# Isotropic averages of the cell samples, d = 3

The first of the three terms, for one solution.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.3 for the samples: `𝔼 |Σ θ_C (g_C(u) - p)|² + 𝔼 |Σ θ_C (j_C(u) - D₀ p)|² ≲_{U r} U min(1, U²
/ r) 𝒟(u)`, with a power of the weights near the cell `C_0` inserted. Since `θ` may be anywhere,
this is the weight of any cell. The pair `X_U` at a load is the sum of a solution for `E` and one
for `E.transpose`, whose energies have the sum `𝒢_U / 2`. The means of the smoothed fields follow
by (7.7). -/
def IsotropicSamples.Stmt : Prop :=
  ∀ (s : WalkConst) (C₀ b : ℝ) (k : ℕ), 1 ≤ C₀ → 0 ≤ b → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ p u, E.IsSolution U p u →
      ∀ (r : ℝ) (θ : (Fin 3 → ℤ) → ℝ), 1 ≤ r → IsBoundedWeight C₀ r θ →
        ∫⁻ x, E.nearWeight k x ^ b * ENNReal.ofReal (E.momentError U (T + Km) p u θ x) ∂E.law ≤
          lossFactor K (U * r) c δ * ENNReal.ofReal (U * min 1 (U ^ 2 / r)) * E.meanEnergy u

end HDHC
