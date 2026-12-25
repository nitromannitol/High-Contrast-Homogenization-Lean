module

public import HDHC.Defs.Assumptions

/-!
# (P1)-(P3) with a random scale that need not be a function of the field

The random scale is `𝓢 ≥ 0`. In `SatisfiesP123` it is a function of the field. Here the
field and `𝓢` are random variables on any probability space, so `𝓢` may have randomness of its own.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The random field `field` on the probability space `(Ω, ℙ)` satisfies (P1), (P2) and (P3), where
the scale `S` of (P3) is any random variable on `Ω`. -/
structure RandomScaleP123 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (field : Ω → CoeffSpace d) (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ) (S : Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ℙ
  measurable_field : Measurable field
  stationary : IsStationaryLaw (ℙ.map field)
  unitRange : IsUnitRangeLaw (ℙ.map field)
  E₀_isSymm : IsSymmetricBlockMat E₀
  E₀_posDef : BlockPosDef E₀
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1
  one_lt_K : 1 < K
  isGauge : IsGauge Ψ K
  measurable_S : Measurable S
  S_nonneg : ∀ ω, 0 ≤ S ω
  tail : ∀ t : ℝ, 0 < t → ℙ.real {ω | t < S ω} ≤ 1 / Ψ t
  bound : ∀ᵐ ω ∂ℙ, ∀ m : ℤ, S ω ≤ (3 : ℝ) ^ m →
    ∀ Q : Cube d, IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m)) Q →
      BlockMatLoewnerLE (responseMatrix Q.toSet (field ω).field)
        (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀)

end HDHC
