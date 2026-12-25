module

public import HDHC.Defs.ThreeStart.Fields

/-!
# The long-distance tail, d = 3

Used.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.10: `𝔼 (|P^χ_{lA} F|² + |P^χ_{lA} J|²) ≤ C_* l^{-26/25} 𝒢_U(b)`, `C_* = (2KU)^c`, for every
kernel in `𝔎₂`, every point, and every `l ≥ 1` for which the shortest radius of `l A` is at least
one. A power of the weight of any cell is inserted. The constant does not depend on `χ` or `l`. -/
def LongTail.Stmt : Prop :=
  ∀ (s : WalkConst) (ρ : Vec 3 → ℝ) (M₁ a : ℝ), IsBump ρ → 0 ≤ M₁ → 0 ≤ a → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (A : Mat 3) (l : ℝ) (χ : Vec 3 → ℝ), A.PosDef →
        opNorm A + opNorm A⁻¹ ≤ (2 * K * U) ^ M₁ → 1 ≤ l → HasRadiusGE (l • A) 1 →
        IsKernel 2 χ → ∀ (y : Vec 3) (z : Fin 3 → ℤ),
          E.fieldMean U ρ b u₁ u₂ χ (l • A) a y z ≤
            ENNReal.ofReal ((2 * K * U) ^ c * l ^ (-(26 / 25) : ℝ) *
              (meanForm T Km b.1 b.2 / √U))

end HDHC
