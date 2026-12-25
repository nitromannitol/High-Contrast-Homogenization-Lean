module

public import HDHC.Defs.Walk.Pairs
public import Mathlib.Analysis.Matrix.Order

/-!
# Comparison of the mean matrices
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.22) for the matrices `M_U = √U T_U` and the form `𝒢_U = G_U / √U`. The first part is for one
level, the second for two levels `Z ≤ U` on the same probability space, whose cell maps satisfy the
comparison of prices with the constant `c₄`. By `|A_U a|² = a · M_U a` the root `A_U` is not needed.
-/
def MeanComparison.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (c₀ : ℝ), 1 ≤ d → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasSolutions K U c₀ →
      ∀ T Km, E.IsMeanMatrix U T Km →
      (∀ p q : Vec d,
        (2 * K) ^ (-c) * (vecNormSq p + vecNormSq q) / U ≤ meanForm T Km p q / √U ∧
        meanForm T Km p q / √U ≤ (2 * K) ^ c * (vecNormSq p + vecNormSq q)) ∧
      (∀ a : Vec d, (2 * K) ^ (-c) * vecNormSq a ≤ √U * a ⬝ᵥ T *ᵥ a ∧
        √U * a ⬝ᵥ T *ᵥ a ≤ (2 * K) ^ c * U * vecNormSq a ∧
        vecNormSq (Km *ᵥ a) ≤ (2 * K) ^ c * (√U * a ⬝ᵥ T *ᵥ a)) ∧
      ∀ (E₂ : WalkEnv d n S) (Z c₄ : ℝ), 1 ≤ Z → Z ≤ U → 1 ≤ c₄ → E₂.IsEnvironment s K Z →
        E₂.law = E.law → E₂.HasSolutions K Z c₀ →
        (∀ᵐ x ∂E.law, ∀ v h : Terminal d n → ℝ, IsZeroTotal h →
          unitPrice U (E.field x 0) v h ≤ c₄ * unitPrice Z (E₂.field x 0) v h ∧
          unitPrice Z (E₂.field x 0) v h ≤ c₄ * (U / Z) * unitPrice U (E.field x 0) v h) →
        ∀ T₂ Km₂, E₂.IsMeanMatrix Z T₂ Km₂ →
          (∀ p q : Vec d,
            meanForm T Km p q / √U ≤ c₄ * (meanForm T₂ Km₂ p q / √Z) ∧
            meanForm T₂ Km₂ p q / √Z ≤ c₄ * (U / Z) * (meanForm T Km p q / √U)) ∧
          ∀ a : Vec d, √Z * a ⬝ᵥ T₂ *ᵥ a ≤ c₄ * (√U * a ⬝ᵥ T *ᵥ a) ∧
            √U * a ⬝ᵥ T *ᵥ a ≤ c₄ * (U / Z) * (√Z * a ⬝ᵥ T₂ *ᵥ a)

end HDHC
