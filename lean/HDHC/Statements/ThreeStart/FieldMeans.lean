module

public import HDHC.Defs.ThreeStart.Fields

/-!
# Isotropic averages of the two fields, d = 3
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.3 for the fields: `𝔼 (|P^χ_{lI} F|² + |P^χ_{lI} J|²) ≲_{U l} U min(1, U² / l) 𝒢_U(b)` at
every point, with one constant for all kernels in `𝔎₂`, and with a power of the weight of any cell
inserted. It follows from `IsotropicSamples.Stmt` and (7.7). -/
def FieldMeans.Stmt : Prop :=
  ∀ (s : WalkConst) (ρ : Vec 3 → ℝ) (a : ℝ), IsBump ρ → 0 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (l : ℝ) (χ : Vec 3 → ℝ), 1 ≤ l → IsKernel 2 χ → ∀ (y : Vec 3) (z : Fin 3 → ℤ),
        E.fieldMean U ρ b u₁ u₂ χ (l • 1) a y z ≤
          lossFactor K (U * l) c δ *
            ENNReal.ofReal (U * min 1 (U ^ 2 / l) * (meanForm T Km b.1 b.2 / √U))

end HDHC
