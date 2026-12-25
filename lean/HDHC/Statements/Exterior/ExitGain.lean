module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The gain for data of mean zero
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E36, for one array and one family of coefficients. If `w` solves the equation inside `B₁` and
its extension has mean zero on the descendants of side `3⁻ᵏ` of each cell of `B₁`, then the energy
in `B₀` is at most `Poly 3^{-k(1-γ)}` times the energy in `B₁`. The room between `B₀` and `B₁` is
that for a smooth cutoff. The case of the cell itself, `k = 0`, is not needed. -/
def ExitGain.Stmt : Prop :=
  ∀ (γ c₁ : ℝ) (k₂ : ℕ), 0 ≤ γ → γ < 1 → 1 ≤ c₁ → ∃ (C : ℝ) (ρ : ℕ), 0 ≤ C ∧
    ∀ (n : ℕ) (R κ₀ : ℝ) (A : (Fin 4 → ℤ) → CellMap 4 n) (H : (Fin 4 → ℤ) → ℝ)
      (m : Contact 4 n → ℝ), IsNetworkField R c₁ κ₀ A H → IsSpeedMass c₁ k₂ A H m →
    ∀ B₀ B₁ : Set (Fin 4 → ℤ), B₁.Finite → latticeNbhd ρ B₀ ⊆ B₁ →
    ∀ (α : (Fin 4 → ℤ) → CoeffSpace 4)
      (Mm : (Fin 4 → ℤ) → Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ),
      IsRobinArray γ R B₁ α H Mm A →
    ∀ (h μ : ℝ), (∀ z ∈ B₁, H z ≤ h) → 0 < μ → μ ≤ 1 →
    ∀ w : Contact 4 n → ℝ, SolvesOn A m μ w (innerContacts n B₁) →
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∀ z ∈ B₁, ∀ p : InnerNode 4 1 n, p.depth = k → (Mm z *ᵥ cellVolt w z) p = 0) →
        regionEnergy A m μ w B₀ ≤
          C * (R * h) ^ C * (3 : ℝ) ^ (-(k * (1 - γ))) * regionEnergy A m μ w B₁

end HDHC
