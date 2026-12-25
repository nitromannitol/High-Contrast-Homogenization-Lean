module

public import HDHC.Defs.Network.Reduction

/-!
# A combination of conditions is one condition

Input.
-/

@[expose] public section

namespace HDHC

/-- The conditions (15) are closed under combinations with nonnegative coefficients `s_i`:
concatenate `√s_i z_i` and `√s_i f_i`, and take the test function with the blocks `√s_i G_i(x, a_i
/ √s_i)` and `δ² = Σ s_i δ_i²`. The number of components changes. -/
def ReductionTestsCombine.Stmt : Prop :=
  ∀ (d n : ℕ) (κ : ℝ), 0 ≤ κ → ∀ (ι : Type) [Fintype ι] (m : ι → ℕ)
    (D : ∀ i, ReductionTest d n (m i)) (s : ι → ℝ), (∀ i, (D i).IsAdmissible κ) →
    (∀ i, 0 ≤ s i) →
      ∃ (k : ℕ) (E : ReductionTest d n k), E.IsAdmissible κ ∧
        (∀ (P : CellMap d n) (t b : ℝ), E.bias P t b = ∑ i, s i * (D i).bias P t b) ∧
        ∀ T : CellMap d n, E.load T = ∑ i, s i * (D i).load T

end HDHC
