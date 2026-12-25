module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Network.Class

/-!
# (3.10) without interior averages: one nonlinear test of the current

Equation (3.10) with `n = 0`. Node (3.10)₀.
-/

@[expose] public section


namespace HDHC

/-- (3.10)₀. Let `v` have mean zero, `E = E_P(v)`, `M ≥ √E`, and let `u` be a voltage gradient with
Lipschitz constant `L` in the voltage and `|u(x, a) - u(y, a)| ≤ β |x - y| (M + |a|)`. Then `|⟨u(·,
v), P v⟩| ≤ L E + c H^c ρ β M √E`, `P = ρ Λ`. -/
def NonlinearTest.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a → ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field z Λ → ∀ (m : ℕ) (v : Terminal d n → Volt m) (M L β : ℝ)
          (u : Vec d → Volt m → Volt m), areaMean v = 0 → √(energy (ρ • Λ) v) ≤ M → 0 ≤ L → 0 ≤ β →
            IsTestFunction β L M u →
              |pairing (ρ • Λ) (fun x => u x.point (v x)) v| ≤
                L * energy (ρ • Λ) v + c * H ^ c * ρ * β * M * √(energy (ρ • Λ) v)

end HDHC
