module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Cell.RefinedTests

/-!
# The current terms of (3.10)
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The second sum of (3.14), Step 4: with the cutoffs `χ_j` of the layers and `v_j = u_j -
u_{j-1}`, `|Σ_{1 ≤ j ≤ N} ∫_Q Σ_i (v_j)_i(x, Z) (𝐚 ∇Z_i) · ∇χ_j| ≤ c L E / ρ + c H^c β M √E`. -/
def LayerFlux.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ a₀ b : ℕ, IsNodeScales d γ a₀ b →
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ n N : ℕ, 1 ≤ n → b * N ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
        ∀ (m : ℕ) (v : Terminal d n → Volt m) (M L β : ℝ), areaMean v = 0 →
          √(energy (ρ • Λ) v) ≤ M → 0 ≤ L → 0 ≤ β →
          ∀ (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
            (g : Fin m → Vec d → ℝ), (∀ i, IsForwardExtension (unitCell 0).toBox
              ((unitCell 0).contacts n (mesh n)⁻¹) a.field (fun x => v x i) (Z i) (g i)) →
            ∀ u : ℕ → Vec d → Volt m → Volt m, (∀ j ≤ N, IsSmoothMap (u j)) →
              IsLayeredTest (b := b) (N := N) β L M (fun p => voltAverage p.cube.toSet Z) u →
              |∑ j ∈ Finset.Icc 1 N, ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
                  fluxDensity a.field (fun y b' => u j y b' - u (j - 1) y b') (layerCutoff a₀ j)
                    Z x| ≤
                c * L * energy (ρ • Λ) v / ρ + c * H ^ c * β * M * √(energy (ρ • Λ) v)

end HDHC
