module

public import HDHC.Defs.Compact.Cutoff

/-!
# Centered prices on one cell
-/

@[expose] public section


namespace HDHC

/-- C11a and the triangle inequality for centered prices, on one cell. The numbers `s`, `b` bound
`ξ` and its Lipschitz constant. -/
def LocalPrices.Stmt : Prop :=
  ∀ (d : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      (∀ (ι : Type) [Fintype ι] (ℓ r : ι → Terminal d n → ℝ), IsZeroTotal (∑ i, r i) →
        √(unitPrice U A (∑ i, ℓ i) (∑ i, r i)) ≤ ∑ i, √(centeredPrice U A (ℓ i) (r i))) ∧
      (∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
        centeredPrice U A ℓ r ≤ c * H ^ c * (b ^ 2 + currentNormSq r)) ∧
      ∀ (ξ v h : Terminal d n → ℝ) (s b : ℝ), (∀ a, |ξ a| ≤ s) → 0 ≤ b → HasLipBound ξ b →
        IsZeroTotal h → √(centeredPrice U A (ξ * v) (ξ * h)) ≤
          c * (s + H ^ c * √U * b) * √(unitPrice U A v h) + c * H ^ c * b * √(areaNormSq v)

end HDHC
