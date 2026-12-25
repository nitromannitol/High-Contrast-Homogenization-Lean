module

public import HDHC.Defs.Compact.Oscillation

/-!
# Oscillation in the directions of the ellipsoid
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C15. The exponent `G` of the region depends on `A` and on the loss `δ`; it comes before `M` and
`w`. The last part is the case `Z = 1`, `l = S_1`, in which no equation is needed. -/
def SmoothedOscillation.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ χ₀ : Vec d → ℝ, IsBump χ₀ → ∀ (s : WalkConst) (N : ℕ) (A δ : ℝ), 0 ≤ A → 0 < δ →
      ∃ G : ℝ, 0 ≤ G ∧ ∀ M w : ℝ, 0 ≤ M → 0 < w → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsChainBelow V 𝔟.compare c N F W →
      F.U ≤ t → (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t → ∀ y₀ : Vec d,
      V.law {x | ¬ ∀ 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
          Set (Sample d S → (Fin d → ℤ) → CellMap d n)),
        ∀ (r : ℝ) (𝒰 : Set (Vec d)) (v f : Contact d n → ℝ)
          (l k₁ : (Fin d → ℤ) → Terminal d n → ℝ),
          W.radius β e E K ≤ r → r ≤ (2 * K * t) ^ M → IsOpen 𝒰 →
          𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1) →
          let 𝒰' := enlarge 𝒰 (((2 * K) ^ G * r) • W.A)
          let g : Vec d → ℝ≥0∞ := fun y =>
            ENNReal.ofReal ((cellStep v y - kernelMean χ₀ (r • W.A) (cellStep v) y) ^ 2)
          (SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ 𝒰' →
            let bound := lossFactor K t C δ * ENNReal.ofReal (r ^ 2 * F.U) *
              loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰'
            ∫⁻ y in 𝒰, g y ≤ bound ∧
              ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g (intVec z) ≤ bound) ∧
          (W.U = 1 → r = W.radius β e E K →
            let bound := lossFactor K t C δ * ENNReal.ofReal F.U *
              loadedEnergy F.U t (𝓐 x) (m x) v 0 0 0 𝒰'
            ∫⁻ y in 𝒰, g y ≤ bound ∧
              ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g (intVec z) ≤ bound)} ≤
        ENNReal.ofReal ((2 * K) ^ C * t ^ (-w))

end HDHC
