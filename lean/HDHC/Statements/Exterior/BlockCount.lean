module

public import HDHC.Defs.Exterior.Blocks
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The variance from the projections on one block
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E51. If `Σ_{j ∉ D} 𝔼 |𝔼[G | X_D, X_j] - 𝔼[G | X_D]|² ≤ P` for every set `D` of the independent
blocks, then `Var G ≤ 8 (2 + log₂ k) P`, `k` the number of blocks. The proof is the Hoeffding
decomposition and a random set `D` that omits each block with probability `1 / (2 k')`, `k'`
dyadic. -/
def BlockCount.Stmt : Prop :=
  ∀ (I J : Type) [Countable I] [Fintype J] [DecidableEq J] (S : I → Type)
    [∀ i, MeasurableSpace (S i)] (near : I → I → Prop) (b : I → J)
    (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q], IsBlockLaw near b Q →
    ∀ G : (∀ i, S i) → ℝ, Measurable G → MemLp G 2 Q → ∀ P : ℝ≥0∞,
      (∀ D : Finset J, blockSum b Q D G ≤ P) →
        evariance G Q ≤ ENNReal.ofReal (8 * (2 + Real.logb 2 (Fintype.card J))) * P

end HDHC
