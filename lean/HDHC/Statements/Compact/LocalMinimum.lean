module

public import HDHC.Defs.Compact.Minimum

/-!
# The local minimum
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- D7, facts. The minimum is measurable; for samples of networks it depends only on the cells of
the allowed region; and the infimum in (7.3) is attained at a correction `(y, h)` that is measurable
in the sample. -/
def LocalMinimum.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (c : ℝ) (F : Level d n S), 1 ≤ c → IsLevel V c F →
    ∀ (r Γ : ℝ) (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d), 0 < r → 1 ≤ Γ → F.A.PosDef →
      (∀ x ∉ ellipsoid x₀ (r • F.A), θ x = 0) →
      let Z := cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))
      AEMeasurable (fun x => localMin F x r x₀ θ b Γ) V.law ∧
      (∀ x x' : Sample d S, (∀ z, IsNetwork (F.net (x z)) ∧ IsNetwork (F.net (x' z))) →
        (∀ z ∈ Z, x z = x' z) → localMin F x r x₀ θ b Γ = localMin F x' r x₀ θ b Γ) ∧
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        (∀ a, Measurable fun x => y x a) ∧ (∀ z a, Measurable fun x => h x z a) ∧
        ∀ᵐ x ∂V.law, IsCorrection Z (y x) (h x) ∧
          localMin F x r x₀ θ b Γ = (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
            loadCost F x (F.U * r ^ 2)⁻¹ (fun z => θ z • b) (y x) (h x)

end HDHC
