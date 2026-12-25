module

public import HDHC.Defs.Walk.Variance

/-!
# The variance of voltage and current averages
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.6): `Var F_b ≲_t (U e_t)^{1/2} t B L_p`. The last hypothesis is (6.5): for each loss `δ <
1/4` there is a deterministic set `D` of starts on which `p · (x - x₀)` is small, and `w` is
negligible off `D` up to the radius `(2K)^b t³`. The number `L_p` does not depend on `δ`; the
profile `𝔠` is also that of (6.5). -/
def FluxVariance.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ), 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ cc : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p x₀ : Vec d) (t B Lp : ℝ)
      (a c : (Fin d → ℤ) → Vec d) (lo hi : Fin d → ℤ),
      IsVarianceSetting E K U b t B prof (Observation.flux a c) lo hi →
      (∀ i, (lo i : ℝ) - 1 / 2 ≤ x₀ i ∧ x₀ i ≤ hi i + 1 / 2) →
      0 < Lp → (2 * K) ^ (-b) * √(vecNormSq p) / √U ≤ Lp →
      (∀ i, 2 * ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ b * t ^ 3) →
      (∀ δ' : ℝ, 0 < δ' → δ' < 1 / 4 → ∃ D : Set (Contact d n),
        (∀ y ∈ D, ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 2 ∧
          |vecDot p (y.point - x₀)| ≤ (2 * K) ^ prof 1 δ' * t ^ (1 / 2 + δ') * Lp) ∧
        ∀ N' : ℝ, 1 ≤ N' →
          ∑' y : {y : Contact d n // y ∉ D ∧ ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 3},
            ∫⁻ x, ENNReal.ofReal
              (t⁻¹ * E.mass x y * E.adjoint U t (Observation.flux a c) x y ^ 2) ∂E.law ≤
          ENNReal.ofReal ((2 * K) ^ prof N' δ' * t ^ (-N') * B)) →
      ProbabilityTheory.evariance (E.observe U p t (Observation.flux a c)) E.law ≤
        lossFactor K t cc δ * ENNReal.ofReal (t * B * Lp) *
          (ENNReal.ofReal U * E.slopeEnergy p t) ^ (1 / 2 : ℝ)

end HDHC
