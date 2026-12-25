module

public import HDHC.Defs.Cell.RefinedTests
public import HDHC.Defs.Cell.RefinedFields

/-!
# (3.10) for smooth tests
-/

@[expose] public section

namespace HDHC

/-- **Proposition 3.2** for voltage gradients `u_j` that are smooth on `ℝ^d × ℝ^m`. -/
def InteriorTestSmooth.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ a₀ b : ℕ, IsNodeScales d γ a₀ b →
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ n N : ℕ, 1 ≤ n → b * N ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
        ∀ Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ, IsInnerMean a.field Mm →
          ∀ (m : ℕ) (v : Terminal d n → Volt m) (M L β : ℝ), areaMean v = 0 →
            √(energy (ρ • Λ) v) ≤ M → 0 ≤ L → 0 ≤ β → ∀ u : ℕ → Vec d → Volt m → Volt m,
              (∀ j ≤ N, IsSmoothMap (u j)) → IsLayeredTest β L M (nodeMean Mm v) u →
                |pairing (ρ • Λ) (fun x => u N x.point (v x)) v| ≤
                  c * L * energy (ρ • Λ) v + c * H ^ c * ρ * β * M * √(energy (ρ • Λ) v)

end HDHC
