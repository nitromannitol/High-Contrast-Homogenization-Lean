import HDHCAudit.Vocabulary

/-!
# (P1)–(P3) for a field and a scale on any probability space

(P3) of the paper asks for a random scale `S ≥ 0`. Here the field `a` and the scale `S` are
functions on a probability space `(Ω, P)`, so `S` need not be a function of the field. (P1) and (P2)
are conditions on the law `P.map a` of the field, and the upper bounds are bounds for that law. This
file is written from Section 1 of the paper, with the words of `HDHCAudit.Vocabulary`.
-/

open MeasureTheory Set Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace HDHCAudit

universe u

variable {d : ℕ}

/-- The assumptions (P1)–(P3) for the random field `a` on `(Ω, P)`, with the parameters `E₀`, `γ`,
`K`, `Ψ` and the random scale `S` of (P3). -/
structure RandomScaleAssumptions {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → Sample d) (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ) (S : Ω → ℝ) : Prop where
  isProbability : IsProbabilityMeasure P
  measurable_field : Measurable a
  /-- (P1): the law of the field is stationary under `ℤ^d`. -/
  stationary : ∀ z : Fin d → ℤ, MeasurePreserving (translate z) (P.map a) (P.map a)
  /-- (P2), for the law of the field: finite range of dependence, at distance one in the maximum
  norm, as in `Assumptions`. -/
  independent : ∀ U V : Set (Space d), MeasurableSet U → MeasurableSet V →
    (∀ x ∈ U, ∀ y ∈ V, ∃ i, 1 ≤ |x i - y i|) →
      ProbabilityTheory.Indep (restrictionSigma U) (restrictionSigma V) (P.map a)
  posDef : E₀.PosDef
  gamma_nonneg : 0 ≤ γ
  gamma_lt_one : γ < 1
  one_lt_K : 1 < K
  /-- `Ψ` is nondecreasing on `[0, ∞)`. -/
  monotone : MonotoneOn Ψ (Ici 0)
  one_le : ∀ t, 0 ≤ t → 1 ≤ Ψ t
  growth : ∀ t, 1 ≤ t → t * Ψ t ≤ Ψ (K * t)
  measurable_scale : Measurable S
  scale_nonneg : ∀ ω, 0 ≤ S ω
  tail : ∀ t, 0 < t → P {ω | t < S ω} ≤ ENNReal.ofReal (1 / Ψ t)
  /-- (P3): almost surely, `A(Q) ≤ (t / r)^γ E₀` for all `t = 3^m ≥ S`, `m ∈ ℤ`, and all triadic
  descendants `Q` of `Q_t` of side `r = t / 3^n`. Here `t / r = 3^n`. -/
  ellipticity : ∀ᵐ ω ∂P, ∀ m : ℤ, S ω ≤ (3 : ℝ) ^ m → ∀ (n : ℕ) (w : Fin d → ℤ),
    (∀ i, 2 * |w i| < 3 ^ n) → ∀ b : Fin d ⊕ Fin d → ℝ,
      energy (descendant ((3 : ℝ) ^ m) n w) (a ω) b ≤ ((3 : ℝ) ^ n) ^ γ * (b ⬝ᵥ E₀ *ᵥ b)

end HDHCAudit
