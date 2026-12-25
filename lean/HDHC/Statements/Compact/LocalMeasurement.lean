module

public import HDHC.Defs.Compact.Oscillation

/-!
# Localization in boxes of the ellipsoid -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C17a. The exponent `G` depends on `A` and `δ` and comes before `M` and `w`. The columns of `O`
are any orthonormal basis of eigenvectors of `A_U`, with eigenvalues `a`. -/
def LocalMeasurement.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (A δ : ℝ), 0 ≤ A → 0 < δ → ∃ G : ℝ, 0 ≤ G ∧
      ∀ M w : ℝ, 0 ≤ M → 0 < w → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      F.U ≤ t → (2 * K) ^ (-A) * (F.U * F.radius β e E K ^ 2) ≤ t → ∀ y₀ : Vec d,
      V.law {x | ¬ ∀ 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
          Set (Sample d S → (Fin d → ℤ) → CellMap d n)),
        ∀ (O : Mat d) (a r r' : Fin d → ℝ) (y₁ : Vec d) (D₀ : ℝ) (v : Contact d n → ℝ),
          IsEigenbasis F.A O a → 1 ≤ D₀ → (∀ i, 0 ≤ r i) →
          (∀ i, r i + (2 * K) ^ G * D₀ * √(t / F.U) * a i ≤ r' i) →
          frameBox O y₁ r' ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1) →
          (∀ z ∈ cellsMeeting (frameBox O y₁ r'), ∀ y : Terminal d n,
            (globalNet (𝓐 x)).op v (glue z y) + t⁻¹ * m x (glue z y) * v (glue z y) = 0) →
          massiveEnergy t (𝓐 x) (m x) v (frameBox O y₁ r) ≤
            lossFactor K t C δ * ENNReal.ofReal D₀⁻¹ *
              massiveEnergy t (𝓐 x) (m x) v (frameBox O y₁ r')} ≤
        ENNReal.ofReal ((2 * K) ^ C * t ^ (-w))

end HDHC
