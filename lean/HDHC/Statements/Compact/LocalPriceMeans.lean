module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.Compact.Decay

/-!
# Expected prices of the first terms
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- C11b: the expected centered prices of the first pair and of the local terms of C10, on every
cell, with a power `r` of the weight of a cell at distance at most `r₀`. The
measurability is a conclusion, because the consumers add these expectations. -/
def LocalPriceMeans.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
    3 ≤ d → 1 ≤ c → 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ (r₀ : ℕ) (r δ : ℝ), 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (k : ℕ) (L : Fin (k + 1) → Mat d) (K' : Fin k → Bool → Mat d) (w Θ : ℝ) (θ : Vec d → ℝ),
        √F.U ≤ w → 0 ≤ Θ → IsSmoothAt w Θ θ → ∀ z z' : Fin d → ℤ, z' ∈ latticeBox r₀ z →
        let X := minCut F ρ χ θ b u₁ u₂ L K'
        let θ' : Terminal d n → ℝ := fun y => kernelMean ρ 1 θ (intVec z + y.point)
        let first : Sample d S → ℝ≥0∞ := fun x =>
          ENNReal.ofReal (V.weight (x z') ^ r * centeredPrice F.U (F.field x z)
            (fun y => θ' y * ((X x).v (glue z y) - (X x).cellValue z))
            fun y => θ' y * (X x).H z y)
        let second : Sample d S → ℝ≥0∞ := fun x =>
          ENNReal.ofReal (V.weight (x z') ^ r * centeredPrice F.U (F.field x z)
            (fun y => (θ (intVec z) - θ' y) * cellFlatVolt b.1 y)
            fun y => (θ (intVec z) - θ' y) * flatCurrent b.2 y + (X x).shift z y)
        (AEMeasurable first V.law ∧
          ∫⁻ x, first x ∂V.law ≤ lossFactor K F.U C δ * ENNReal.ofReal (Θ ^ 2)) ∧
        AEMeasurable second V.law ∧
          ∫⁻ x, second x ∂V.law ≤ lossFactor K F.U C δ * ENNReal.ofReal (Θ ^ 2 * F.U / w ^ 2)

end HDHC
