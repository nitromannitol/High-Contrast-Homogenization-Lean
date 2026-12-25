module

public import HDHC.Defs.Cell.RefinedFields

/-!
# (3.16): sums over the descendants in a layer
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.16). For finitely many descendants of side `s = 3^{-k}` in the layer of width `t = 3^{-j}`,
`E = E_P(v)`: `Σ_D s^{d-1} m_D (M + |Z_D|) ≤ c H s^{-γ/2} √t M √E` and `Σ_D s^{d-1} m_D² ≤ s^{1-γ}
E`. -/
def LayerSums.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
        ∀ (m : ℕ) (v : Terminal d n → Volt m) (M : ℝ), areaMean v = 0 → √(energy (ρ • Λ) v) ≤ M →
          ∀ (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
            (g : Fin m → Vec d → ℝ), (∀ i, IsForwardExtension (unitCell 0).toBox
              ((unitCell 0).contacts n (mesh n)⁻¹) a.field (fun x => v x i) (Z i) (g i)) →
            ∀ (j k : ℕ) (𝒟 : Finset (Cube d)), (∀ D ∈ 𝒟, IsTriadicDescendant (unitCell 0) D ∧
              D.side = mesh k ∧ D.toSet ⊆ boundaryLayer d (mesh j)) →
              ∑ D ∈ 𝒟, D.side ^ (d - 1) * cubeSize γ ρ D a.field Z *
                  (M + ‖voltAverage D.toSet Z‖) ≤
                c * H * mesh k ^ (-(γ / 2)) * √(mesh j) * M * √(energy (ρ • Λ) v) ∧
              ∑ D ∈ 𝒟, D.side ^ (d - 1) * cubeSize γ ρ D a.field Z ^ 2 ≤
                mesh k ^ (1 - γ) * energy (ρ • Λ) v

end HDHC
