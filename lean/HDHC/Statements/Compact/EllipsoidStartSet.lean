module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Compact.StartSet

/-!
# The hypothesis (6.5) for data in an ellipsoid
-/

@[expose] public section

open Matrix

namespace HDHC

/-- C17b: (6.5) holds with `L_p = |A_U p| / √U` if the data are supported in `x₀ + (2K)^b √(t/U) A_U
B(0,1)`. The exponent `b'` does not depend on the loss, as (6.6) requires; the set of starts is cut
at the distance `(2K)^{b'} t²`, which is part of `HasStartSet`. The other hypothesis of
`FluxVariance` on `L_p` is the first conclusion. -/
def EllipsoidStartSet.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (A b : ℝ) (prof : ℝ → ℝ → ℝ), 0 ≤ A → 0 ≤ b →
      ∃ (b' : ℝ) (prof' : ℝ → ℝ → ℝ), b ≤ b' ∧ (∀ q δ, prof q δ ≤ prof' q δ) ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      F.U ≤ t → (2 * K) ^ (-A) * (F.U * F.radius β e E K ^ 2) ≤ t →
      ∀ 𝓦 ∈ ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} : Set (WalkEnv d n S)),
      ∀ (p x₀ : Vec d) (B : ℝ) (a c' : (Fin d → ℤ) → Vec d) (lo hi : Fin d → ℤ),
        let Lp := √(vecNormSq (F.A *ᵥ p)) / √F.U
        IsVarianceSetting 𝓦 K F.U b t B prof (Observation.flux a c') lo hi →
        (∀ z, a z ≠ 0 ∨ c' z ≠ 0 →
          intVec z ∈ ellipsoid x₀ (((2 * K) ^ b * √(t / F.U)) • F.A)) →
        (2 * K) ^ (-b') * √(vecNormSq p) / √F.U ≤ Lp ∧ HasStartSet 𝓦 K F.U b' t B Lp prof' p x₀ a c'

end HDHC
