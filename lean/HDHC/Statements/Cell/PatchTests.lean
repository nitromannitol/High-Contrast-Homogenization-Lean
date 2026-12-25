module

public import HDHC.Defs.Cell.Patch
public import HDHC.Defs.Network.Class

/-!
# Lemma 3.1: nonlinear tests on boundary patches

The paper takes `M = 1`; the general case follows by scaling.
-/

@[expose] public section


namespace HDHC

/-- **Lemma 3.1.** For a `(κ, N)`-family `ψ_i` at side `r ≥ ε`, a voltage `v` with values in `ℝ^m`,
mean zero and `E_P(v) ≤ M²`, and functions with `|φ_i(a) - φ_i(b)| ≤ (M + |a| + |b|) |a - b|`, `Σ_i
|⟨Λᵀ ψ_i, φ_i(v)⟩| ≤ c H^c r^{-ζ} M E_P(v)^{1/2}`, `ζ = (1 + γ) / 2`, `P = ρ Λ`. The constant does
not depend on `m` or on the number of functions. -/
def PatchTests.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ κ : ℝ, 1 ≤ κ → ∀ N : ℕ, ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a → ∀ n k : ℕ, 1 ≤ n → k ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field z Λ → ∀ (ι : Type) [Fintype ι] (ψ : ι → Vec d → ℝ) (y : ι → Vec d),
          IsPatchFamily (unitCell z) κ N (mesh k) ψ y →
            ∀ (m : ℕ) (v : Terminal d n → Volt m) (M : ℝ) (φ : ι → Volt m → ℝ), areaMean v = 0 →
              0 < M → energy (ρ • Λ) v ≤ M ^ 2 →
              (∀ i s t, |φ i s - φ i t| ≤ (M + ‖s‖ + ‖t‖) * ‖s - t‖) →
                ∑ i, |pairing Λ (fun x => ψ i ((unitCell z).position x)) (fun x => φ i (v x))| ≤
                  c * H ^ c * mesh k ^ (-((1 + γ) / 2)) * (M * √(energy (ρ • Λ) v))

end HDHC
