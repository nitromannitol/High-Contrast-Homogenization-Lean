module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The entropy identity
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E35 at one node. `j` are the rates to the other nodes, `k` is the killing rate `μ m_x`; `p₀`,
`p y`, `b` are the laws of the final label from this node, from the node `y`, and at killing. The
only fact on the chain that is used is the equation for `p₀`. If a rate is not zero, `p₀ i = 0`
implies `p y i = 0`, so the conventions of `relEntropy` for zero denominators do not matter. -/
def EntropyIdentity.Stmt : Prop :=
  ∀ (V ι : Type) [Fintype V] [Fintype ι] (j : V → ℝ) (k : ℝ) (p₀ b : ι → ℝ) (p : V → ι → ℝ),
    (∀ y, 0 ≤ j y) → 0 ≤ k → 0 < ∑ y, j y + k → IsProbVector p₀ → IsProbVector b →
    (∀ y, IsProbVector (p y)) → (∀ i, (∑ y, j y + k) * p₀ i = ∑ y, j y * p y i + k * b i) →
    let I := ∑ y, j y * relEntropy (p y) p₀ + k * relEntropy b p₀
    (∀ y, 0 ≤ j y * relEntropy (p y) p₀) ∧ 0 ≤ k * relEntropy b p₀ ∧
    (∀ q : ι → ℝ, IsProbVector q → (∀ i, 0 < q i) →
      I = ∑ y, j y * (relEntropy (p y) q - relEntropy p₀ q) +
        k * (relEntropy b q - relEntropy p₀ q)) ∧
    ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) →
      1 / 4 * ∑ y, j y * (∑ i, p y i * a i - ∑ i, p₀ i * a i) ^ 2 ≤ I

end HDHC
