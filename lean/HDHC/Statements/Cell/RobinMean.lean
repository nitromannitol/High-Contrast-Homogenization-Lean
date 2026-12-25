module

public import HDHC.Defs.Cell.Contacts

/-!
# (3.3): the mean oscillation of a terminal voltage

For voltages with several components, sum over the components.
-/

@[expose] public section


namespace HDHC

/-- (3.3): `‖z - z̄‖²_ω ≤ c H E_P(z)` with `P = ρ Λ`, for a unit cell with (2.1) and its Robin map.
-/
def RobinMean.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a → ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field z Λ → ∀ v : Terminal d n → ℝ,
          areaNormSq (fun x => v x - areaMean v) ≤ c * H * energy (ρ • Λ) v

end HDHC
