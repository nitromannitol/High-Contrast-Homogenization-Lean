module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Network.Price

/-!
# (4.2) for the Robin map

Equation (4.2), at the level `U = R`.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (4.2) at the top level: for a unit cell with (2.1), where `ρ = √R`, the maps `Λ / √R` and `Λᵀ /
√R` are regular cell maps at level `R` with weight `H` and a structure constant `c(d, γ)`. -/
def RobinCellBounds.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (R H : ℝ), 1 ≤ R → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ (√R) H (unitCell z) a → ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field z Λ →
          IsRegularCellMap R c H ((√R)⁻¹ • Λ) ∧ IsRegularCellMap R c H ((√R)⁻¹ • Λᵀ)

end HDHC
