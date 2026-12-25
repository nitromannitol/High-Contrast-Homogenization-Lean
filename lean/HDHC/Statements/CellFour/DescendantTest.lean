module

public import HDHC.Defs.Cell.RefinedFields

/-!
# (3.11): a nonlinear test on a descendant
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.11). Let `div 𝐚 ∇u_i = 0` in a descendant `D` of side `s`, and let `W` be a smooth voltage
gradient on `D`, `L`-Lipschitz in the voltage, with `|W(x,a) - W(y,a)| ≤ |x - y| (B + C₁ |a -
u_D|)`. Then `|∫_D ∇[W(x, u)] : 𝐚 ∇u| ≤ L E_D / ρ + c H^c s^{d-1} m_D (B + C₁ m_D)`. The text has
`u = Z`, a forward extension; only the equation in `D` is used. -/
def DescendantTest.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ D : Cube d, IsTriadicDescendant (unitCell 0) D →
        ∀ (m : ℕ) (u : Fin m → H1Function D.toBox.toSet), (∀ i, IsWeakSolution a.field (u i)) →
          ∀ (W : Vec d → Volt m → Volt m) (L B C₁ : ℝ), 0 ≤ L → 0 ≤ B → 0 ≤ C₁ →
            IsSmoothMap W → IsVoltageGradientOn D.toBox.closedSet W →
            (∀ x ∈ D.toBox.closedSet, ∀ b b', ‖W x b - W x b'‖ ≤ L * ‖b - b'‖) →
            (∀ x ∈ D.toBox.closedSet, ∀ y ∈ D.toBox.closedSet, ∀ b, ‖W x b - W y b‖ ≤
              eucDist x y * (B + C₁ * ‖b - voltAverage D.toSet u‖)) →
              |∫ x in D.toSet, testDensity a.field W u x| ≤ L * gradEnergy D.toSet a.field u +
                c * H ^ c * D.side ^ (d - 1) * cubeSize γ ρ D a.field u *
                  (B + C₁ * cubeSize γ ρ D a.field u)

end HDHC
