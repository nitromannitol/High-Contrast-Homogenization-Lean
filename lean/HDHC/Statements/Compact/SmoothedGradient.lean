module

public import HDHC.Defs.Compact.Oscillation

/-!
# The smoothed gradient of a solution
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C14. The exponent `G` of the region depends on the standard list only. The exceptional set comes
before `l`, `𝒰`, the solution and the loads. Both sides are squared. The second bound is the
counting norm on a shifted lattice. -/
def SmoothedGradient.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∃ G : ℝ, 0 ≤ G ∧ ∀ χ₀ : Vec d → ℝ, IsBump χ₀ →
      ∀ (s : WalkConst) (N k : ℕ) (A M w δ : ℝ), 0 ≤ A → 0 ≤ M → 0 < w → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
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
          SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ 𝒰' →
          ∀ i ≤ k, ∀ j : Fin i → Fin d,
            let L := r • W.A
            let g : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (vecNormSq (coordDeriv L j
              (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ L (cellStep v)) y') y))
            let bound := lossFactor K t C δ * ENNReal.ofReal F.U *
              loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰'
            ∫⁻ y in 𝒰, g y ≤ bound ∧
              ∀ y₁ : Vec d, ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ 𝒰}, g (intVec z + y₁) ≤ bound} ≤
        ENNReal.ofReal ((2 * K) ^ C * t ^ (-w))

end HDHC
