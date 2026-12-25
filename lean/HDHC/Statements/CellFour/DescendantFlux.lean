module

public import HDHC.Defs.Cell.RefinedFields

/-!
# (3.12): the current of a nonlinear test on a descendant
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.12). As (3.11), for `W` that does not depend on `x`, with `|W(a)| ≤ B + C₁ |a - u_D|`, and a
smooth `χ` with `|∇χ| + s |∇²χ| ≤ K` on `D`: `|∫_D Σ_i W_i(u) (𝐚 ∇u_i) · ∇χ| ≤ c K (s L E_D / ρ +
H^c s^{d-1} m_D (B + C₁ m_D))`. The norms of the derivatives are those for the maximum norm of
`ℝ^d`. -/
def DescendantFlux.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ D : Cube d, IsTriadicDescendant (unitCell 0) D →
        ∀ (m : ℕ) (u : Fin m → H1Function D.toBox.toSet), (∀ i, IsWeakSolution a.field (u i)) →
          ∀ (W : Volt m → Volt m) (Φ : Volt m → ℝ) (χ : Vec d → ℝ) (L B C₁ K : ℝ), 0 ≤ L → 0 ≤ B →
            0 ≤ C₁ → ContDiff ℝ (⊤ : ℕ∞) W → (∀ b, HasGradientAt Φ (W b) b) →
            (∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖) →
            (∀ b, ‖W b‖ ≤ B + C₁ * ‖b - voltAverage D.toSet u‖) → ContDiff ℝ (⊤ : ℕ∞) χ →
            (∀ x ∈ D.toBox.closedSet,
              ‖iteratedFDeriv ℝ 1 χ x‖ + D.side * ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K) →
              |∫ x in D.toSet, fluxDensity a.field (fun _ => W) χ u x| ≤
                c * K * (D.side * L * gradEnergy D.toSet a.field u +
                  H ^ c * D.side ^ (d - 1) * cubeSize γ ρ D a.field u *
                    (B + C₁ * cubeSize γ ρ D a.field u))

end HDHC
