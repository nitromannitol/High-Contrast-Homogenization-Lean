module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Cell.RefinedTests

/-!
# The volume terms of (3.10)
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The first sum of (3.14), Step 3: with the weights `θ_j` of the layers, `|Σ_{j ≤ N} ∫_Q θ_j
∇[u_j(x, Z)] : 𝐚 ∇Z| ≤ c L E / ρ + c H^c β M √E`. -/
def LayerVolume.Stmt : Prop :=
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
              |∑ j ∈ Finset.range (N + 1), ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
                  layerWeight a₀ N j x * testDensity a.field (u j) Z x| ≤
                c * L * energy (ρ • Λ) v / ρ + c * H ^ c * β * M * √(energy (ρ • Λ) v)

end HDHC
