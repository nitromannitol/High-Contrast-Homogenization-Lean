module

public import HDHC.Defs.Cell.RefinedFields

/-!
# (3.15): the forward extension near the boundary
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.15), squared. Let `Z` be the forward extension of a voltage with mean zero and `E_P(v) ≤
M²`, `P = ρ Λ`. In the layer of triadic width `t = 3^{-k}`: `∫ (M + |Z|)² ≤ c H² t M²`. -/
def LayerMass.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
        ∀ (m : ℕ) (v : Terminal d n → Volt m) (M : ℝ), areaMean v = 0 → √(energy (ρ • Λ) v) ≤ M →
          ∀ (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
            (g : Fin m → Vec d → ℝ), (∀ i, IsForwardExtension (unitCell 0).toBox
              ((unitCell 0).contacts n (mesh n)⁻¹) a.field (fun x => v x i) (Z i) (g i)) →
            ∀ k : ℕ, ∫ x in boundaryLayer d (mesh k), (M + ‖valueOf Z x‖) ^ 2 ≤
              c * H ^ 2 * mesh k * M ^ 2

end HDHC
