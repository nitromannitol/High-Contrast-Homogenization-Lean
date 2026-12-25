module

public import HDHC.Defs.Network.Reduction

/-!
# Finitely many conditions bound the rates

Input.
-/

@[expose] public section

namespace HDHC

/-- There is one admissible datum for each terminal such that the conditions (15) for these data
bound the diagonal entries of the network `T`: `T(x, x) ≤ 128 P(x, x)`. (Take `f` a centered
coordinate vector, `z = -2 f`, `G = 0`, `δ = 0`.) -/
def ReductionTestsBound.Stmt : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → ∀ κ t b : ℝ, 0 ≤ κ → 0 ≤ t → 0 ≤ b → ∀ P : CellMap d n, IsNetwork P →
    ∃ D : Terminal d n → ReductionTest d n 1, (∀ x, (D x).IsAdmissible κ) ∧
      ∀ T : CellMap d n, IsNetwork T → (∀ x, 0 ≤ (D x).load T + (D x).bias P t b) →
        ∀ x, T x x ≤ 128 * P x x

end HDHC
