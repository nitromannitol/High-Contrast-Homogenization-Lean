module

public import HDHC.Defs.Three.FirstSize

/-!
# A second completion of partial data

The completion in the proof of node AC19c, d.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- Let `Y` be a measurable function on a standard Borel probability space `(Ω, Q)`. There is a law
`γ` of pairs, both with the law `Q`, with the same value of `Y` almost surely, such that for every
square integrable `F` the variance is the one of `𝔼[F | Y]` plus half the mean square of `F(x₁) -
F(x₂)`. Under `γ` the two points are conditionally independent given `Y`; only the stated properties
are used. The kernel is a regular conditional law. -/
def ConditionalCompletion.Stmt : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    [StandardBorelSpace Ω'] (Q : Measure Ω) [IsProbabilityMeasure Q] (Y : Ω → Ω'), Measurable Y →
    ∃ γ : Measure (Ω × Ω), γ.map Prod.fst = Q ∧ γ.map Prod.snd = Q ∧
      (∀ᵐ x ∂γ, Y x.1 = Y x.2) ∧ ∀ F : Ω → ℝ, Measurable F → MemLp F 2 Q →
        evariance F Q = evariance (Q[F | MeasurableSpace.comap Y inferInstance]) Q +
          2⁻¹ * ∫⁻ x, ENNReal.ofReal ((F x.1 - F x.2) ^ 2) ∂γ


end HDHC
