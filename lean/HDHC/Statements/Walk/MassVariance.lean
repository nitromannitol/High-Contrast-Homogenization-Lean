module

public import HDHC.Defs.Walk.Variance

/-!
# The variance of mass averages
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.4): `𝔼 F_m = 0` and `Var F_m ≲_t √U t² e_t Σ_z r_z²`. -/
def MassVariance.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (b : ℝ), 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (t : ℝ) (r : (Fin d → ℤ) → ℝ)
      (lo hi : Fin d → ℤ), U ≤ t → (∀ i, ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ b * t) →
      (∀ z ∉ Finset.Icc lo hi, r z = 0) →
        MemLp (E.massAverage p t r) 2 E.law ∧ ∫ x, E.massAverage p t r x ∂E.law = 0 ∧
        ProbabilityTheory.evariance (E.massAverage p t r) E.law ≤
          lossFactor K t c δ * ENNReal.ofReal (√U * t ^ 2 * ∑ z ∈ Finset.Icc lo hi, r z ^ 2) *
            E.slopeEnergy p t

end HDHC
