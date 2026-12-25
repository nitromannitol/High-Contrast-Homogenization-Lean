module

public import HDHC.Defs.Compact.StartSet

/-!
# The hypothesis (6.5) for isotropic data
-/

@[expose] public section


namespace HDHC

/-- C6b: (6.5) holds with `L_p = |p|` if the data are supported in a ball of radius `(2K)^b √t`
about `x₀`. The exponent `b` and the profile become larger; `IsVarianceSetting` is monotone in both,
so `FluxVariance` applies with the new ones. -/
def StartSet.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ), 1 ≤ d → 0 ≤ b →
    ∃ (b' : ℝ) (prof' : ℝ → ℝ → ℝ), b ≤ b' ∧ (∀ q δ, prof q δ ≤ prof' q δ) ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p x₀ : Vec d) (t B : ℝ)
      (a c : (Fin d → ℤ) → Vec d) (lo hi : Fin d → ℤ),
      IsVarianceSetting E K U b t B prof (Observation.flux a c) lo hi →
      (∀ z, a z ≠ 0 ∨ c z ≠ 0 → ‖intVec z - x₀‖ ≤ (2 * K) ^ b * √t) →
      HasStartSet E K U b' t B √(vecNormSq p) prof' p x₀ a c

end HDHC
