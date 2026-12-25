module

public import HDHC.Defs.Cell.RefinedTests

/-!
# Networks with the conditions (4.5)
-/

@[expose] public section

namespace HDHC

/-- For one cell with the bound (2.1), a parent level and finitely many child levels, there are
networks on the terminals and nodes that satisfy all conditions (4.5a), (4.5b). -/
def NodeSystemExists.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ a₀ b : ℕ, IsNodeScales d γ a₀ b →
    ∃ C₀ c : ℝ, 32 ≤ C₀ ∧ 1 ≤ c ∧ ∀ (ρ H l B : ℝ), 1 ≤ H → 1 ≤ l → l < ρ → c * H ^ c ≤ B →
      ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
        ∀ n : ℕ, b * nodeDepth l ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
          ∀ Mm : Matrix (InnerNode d b (nodeDepth l)) (Terminal d n) ℝ, IsInnerMean a.field Mm →
            ∀ (ι : Type) [Fintype ι] (li : ι → ℝ), (∀ i, 1 ≤ li i ∧ li i < l) →
              ∃ (T : RefinedMap d n b (nodeDepth l)) (Tc : ι → RefinedMap d n b (nodeDepth l)),
                IsNetwork T ∧ (∀ i, IsNetwork (Tc i)) ∧
                  IsNodeSystem C₀ B ρ l li (ρ • Λ) Mm T Tc

end HDHC
