module

public import HDHC.Defs.Cell.RefinedTests

/-!
# Area norm and interior means of a voltage with mean zero

Proposition `c:p4.1i`, Step 5, the bound before (4.10).
-/

@[expose] public section

namespace HDHC

/-- For a voltage with mean zero and `P = ρ Λ`: `‖v‖_ω ≤ c H √E_P(v)`, and the mean over a cube of
side `h_1` of the forward extension is at most `c H √E_P(v)`. The first is (3.3), the second is
(3.15) for the whole cell. The constant depends on `d`, `γ`, `b`. -/
def InnerMeanBound.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ b : ℕ, ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ n N : ℕ, 1 ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
        ∀ Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ, IsInnerMean a.field Mm →
          ∀ (m : ℕ) (v : Terminal d n → Volt m), areaMean v = 0 →
            areaNormSq v ≤ (c * H) ^ 2 * energy (ρ • Λ) v ∧
            ∀ p : InnerNode d b N, p.depth = 1 →
              ‖nodeMean Mm v p‖ ≤ c * H * √(energy (ρ • Λ) v)

end HDHC
