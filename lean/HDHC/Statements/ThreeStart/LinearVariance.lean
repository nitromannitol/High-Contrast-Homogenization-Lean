module

public import HDHC.Defs.ThreeStart.Basic

/-!
# Variance of a deterministic linear observation

Replaced. For every `d ≥ 2`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.2: `Var F_b ≲_t U e_t · t (1 + r / √t) · Σ_C (|a_C|² + |c_C|²)` for data in a box of side `r
≤ C₀ t`. It is (6.6) with `L_p = (1 + r / √t) |p|`; the constant depends on `C₀` and on the
structure constants. That `F_b` is square integrable is part of the claim. -/
def LinearVariance.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (C₀ : ℝ), 2 ≤ d → 1 ≤ C₀ → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ (p : Vec d) (t : ℝ) (r : ℕ) (z₀ : Fin d → ℤ) (a c' : (Fin d → ℤ) → Vec d),
      U ≤ t → 1 ≤ r → (r : ℝ) ≤ C₀ * t →
      (Observation.flux a c').SupportedIn (cubeCells z₀ r) →
        MemLp (E.observe U p t (Observation.flux a c')) 2 E.law ∧
        ProbabilityTheory.evariance (E.observe U p t (Observation.flux a c')) E.law ≤
          lossFactor K t c δ * ENNReal.ofReal (U * (t * (1 + r / √t)) *
            ∑ z ∈ cubeCells z₀ r, (vecNormSq (a z) + vecNormSq (c' z))) * E.slopeEnergy p t

end HDHC
