module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Network.Class

/-!
# (4.1) for the Robin map

Node (4.1)_R.
-/

@[expose] public section


namespace HDHC

/-- (4.1) for the Robin map `Λ` of a unit cell with (2.1): `Λ ∈ 𝓡(ρ, B)` for every `B ≥ c H^c`. In
the units of Section 2, `ρ = √R`. -/
def RobinClass.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a → ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field z Λ → ∀ B : ℝ, c * H ^ c ≤ B → InClass ρ B Λ

end HDHC
