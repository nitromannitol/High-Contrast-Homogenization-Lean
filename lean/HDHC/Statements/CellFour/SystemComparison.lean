module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The conditions (4.5) give the comparison of levels
-/

@[expose] public section

namespace HDHC

/-- The maps obtained by elimination from a solution of (4.5a), (4.5b) satisfy the comparison (14)
with `C₀` in place of 32, for the parent and `P` and for each child and the parent. For the first
take `ẑ(p_D) = Z_D`; the matrix `Mm` is arbitrary. -/
def SystemComparison.Stmt : Prop :=
  ∀ (d n b N : ℕ), 1 ≤ d → ∀ (ι : Type) (C₀ B ρ l : ℝ) (li : ι → ℝ), 32 ≤ C₀ → 4 ≤ B → 1 ≤ l →
    l < ρ → (∀ i, 1 ≤ li i ∧ li i < l) →
      ∀ (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (T : RefinedMap d n b N)
        (Tc : ι → RefinedMap d n b N), IsNetwork P → IsNetwork T → (∀ i, IsNetwork (Tc i)) →
        IsNodeSystem C₀ B ρ l li P Mm T Tc →
          ∀ ΛV : CellMap d n, IsElimination T ΛV →
            (∀ z f : Terminal d n → ℝ, 0 ≤ C₀ * energy P z + energy ΛV f + pairing ΛV z f +
              l / ρ * pairing P f z) ∧
            ∀ i, ∀ ΛU : CellMap d n, IsElimination (Tc i) ΛU → ∀ z f : Terminal d n → ℝ,
              0 ≤ C₀ * energy ΛV z + energy ΛU f + pairing ΛU z f + li i / l * pairing ΛV f z

end HDHC
