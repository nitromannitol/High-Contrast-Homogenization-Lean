module

public import HDHC.Defs.Walk.Variance

/-!
# The hypothesis (6.5) as a predicate
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- (6.5) for the second observation, with the numbers `L_p` and `B`: this is word for word the last
hypothesis of `FluxVariance`. -/
def HasStartSet {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (K U b t B Lp : ℝ)
    (prof : ℝ → ℝ → ℝ) (p x₀ : Vec d) (a c : (Fin d → ℤ) → Vec d) : Prop :=
  ∀ δ' : ℝ, 0 < δ' → δ' < 1 / 4 → ∃ D : Set (Contact d n),
    (∀ y ∈ D, ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 2 ∧
      |vecDot p (y.point - x₀)| ≤ (2 * K) ^ prof 1 δ' * t ^ (1 / 2 + δ') * Lp) ∧
    ∀ N' : ℝ, 1 ≤ N' →
      ∑' y : {y : Contact d n // y ∉ D ∧ ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 3},
        ∫⁻ x, ENNReal.ofReal
          (t⁻¹ * E.mass x y * E.adjoint U t (Observation.flux a c) x y ^ 2) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ prof N' δ' * t ^ (-N') * B)

end HDHC
