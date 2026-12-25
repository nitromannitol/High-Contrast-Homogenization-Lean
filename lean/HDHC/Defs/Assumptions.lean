module

public import HDHC.Defs.Response
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Assumption (P3) and the class of laws
-/

@[expose] public section

open MeasureTheory

namespace HDHC

noncomputable section

variable {d : ℕ}

/-- The conditions on the function `Ψ` in (P3): increasing on `[0, ∞)`, at least one there, and
`Ψ(K t) ≥ t Ψ(t)` for `t ≥ 1`. -/
structure IsGauge (Ψ : ℝ → ℝ) (K : ℝ) : Prop where
  monotone : MonotoneOn Ψ (Set.Ici 0)
  one_le : ∀ t : ℝ, 0 ≤ t → 1 ≤ Ψ t
  growth : ∀ t : ℝ, 1 ≤ t → t * Ψ t ≤ Ψ (K * t)

/-- (P3), with the matrix `E₀`, the exponent `γ`, the function `Ψ`, the constant `K` and the random
scale `𝓢`. -/
structure CoarseEllipticity (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (γ K : ℝ)
    (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ) : Prop where
  E₀_isSymm : IsSymmetricBlockMat E₀
  E₀_posDef : BlockPosDef E₀
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1
  one_lt_K : 1 < K
  isGauge : IsGauge Ψ K
  measurable_S : Measurable S
  S_nonneg : ∀ a, 0 ≤ S a
  tail : ∀ t : ℝ, 0 < t → P.real {a | t < S a} ≤ 1 / Ψ t
  bound : ∀ᵐ a ∂P, ∀ m : ℤ, S a ≤ (3 : ℝ) ^ m →
    ∀ Q : Cube d, IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m)) Q →
      BlockMatLoewnerLE (responseMatrix Q.toSet a.field)
        (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀)

/-- `P` is a probability law that satisfies (P1), (P2) and (P3) with the listed data. -/
structure SatisfiesP123 (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (γ K : ℝ)
    (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  stationary : IsStationaryLaw P
  unitRange : IsUnitRangeLaw P
  coarse : CoarseEllipticity P E₀ γ K Ψ S

end

end HDHC
