module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The conditions (4.5) are not separated
-/

@[expose] public section

namespace HDHC

/-- If the parts of (4.5a), (4.5b) with the unknown networks are nonpositive on every permutation
network, then the constant part is nonnegative: (4.7) is impossible for `B ≥ c H^c`. Here `P = ρ Λ`
for the Robin map `Λ` of the cell at the origin. -/
def NoNodeObstruction.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ a₀ b : ℕ, IsNodeScales d γ a₀ b →
    ∃ C₀ c : ℝ, 32 ≤ C₀ ∧ 1 ≤ c ∧ ∀ (ρ H l B : ℝ), 1 ≤ H → 1 ≤ l → l < ρ → c * H ^ c ≤ B →
      ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
        ∀ n : ℕ, b * nodeDepth l ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
          ∀ Mm : Matrix (InnerNode d b (nodeDepth l)) (Terminal d n) ℝ, IsInnerMean a.field Mm →
            ∀ (ι : Type) [Fintype ι] (li : ι → ℝ), (∀ i, 1 ≤ li i ∧ li i < l) →
              ∀ O : NodeObstruction d n b (nodeDepth l) ι, O.IsObstruction B l li →
                0 ≤ parentBias C₀ (l / ρ) (ρ • Λ) Mm O.D O.zh +
                  (O.D.defect B + ∑ i, (O.Di i).defect B)

end HDHC
