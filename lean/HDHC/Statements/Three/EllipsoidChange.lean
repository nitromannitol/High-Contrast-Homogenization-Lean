module

public import HDHC.Defs.Three.Tests

/-!
# The change of a test when the networks change on ellipsoids
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC17, for every `d ≥ 3` and every shape. The order of the constants is: the region `M'` of the
changes and the loss `δ`, then the enlargement `Γ = (2K)^G`, then the exponent `w₀` of the
probability and the region `M₂` on which the good event controls the masses, then `C`. So `M₂` may
depend on `Γ`, as the use in AC18c requires.

For arrays `x₁`, `x₂` in the good event, and for all sets `D` of changes at once, the square of
the change is at most `(2K)^C T^δ` times the sums of `G₁(x₁)` and of `G₂(x₂)` over `D⁺`. Only the
maps at the level `U` and the mass enter the hypothesis on `D`. In the proof `G₁` consists of the
energy and mass of the adjoint solution, the price of the corrected test and its data, and `G₂` of
the local energy `e_z` and `|p|²/t`; only the properties stated here are used later. The changes,
and the data of the test, lie in the ball of radius `T^{M'}` about any cell `z₀`. -/
def EllipsoidChange.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ (s : WalkConst) (c E M M' δ : ℝ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' → 0 < δ →
    ∃ G : ℝ, 0 ≤ G ∧ ∀ w₀ M₂ : ℝ, 0 < w₀ → 0 < M₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := (2 * K * F.U) ^ M
      ∀ t : ℝ, F.U * r ^ 2 ≤ t → t ≤ T → ∀ (side : Bool) (o : Observation d) (B : ℝ),
        F.IsTest side (m₀ + d + 2) r T t o B → ∀ z₀ : Fin d → ℤ,
        o.SupportedIn (latticeBall z₀ (T ^ M')) → ∀ p : Vec d,
        let W := F.sideEnv V m κ₀ side
        ∃ (good : Set (Sample d S)) (G₁ G₂ : (Fin d → ℤ) → Sample d S → ℝ≥0∞),
          MeasurableSet good ∧ (∀ z, Measurable (G₁ z)) ∧ (∀ z, Measurable (G₂ z)) ∧
          V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
          (∀ x ∈ good, ∑' z, G₁ z x ≤ lossFactor K T C δ * ENNReal.ofReal B ∧
            ∀ z ∈ latticeBall z₀ (T ^ M₂), faceSum z (m x) ≤ (2 * K) ^ C * T ^ δ) ∧
          (∀ z, ∫⁻ x, G₂ z x ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ C) * W.slopeEnergy p t) ∧
          ∀ x₁ ∈ good, ∀ x₂ ∈ good, ∀ D ⊆ latticeBall z₀ (T ^ M'),
            ContainsChanges D (F.field x₁) (F.field x₂) (m x₁) (m x₂) →
            let D' := enlargeCells ((2 * K) ^ G • F.L β e E K) D
            ENNReal.ofReal ((W.observe F.U p t o x₂ - W.observe F.U p t o x₁) ^ 2) ≤
              lossFactor K T C δ * (∑' z : D', G₁ z x₁) * ∑' z : D', G₂ z x₂

end HDHC
