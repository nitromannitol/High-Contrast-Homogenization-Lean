module

public import HDHC.Defs.Walk.Companion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The companions in use
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- (a) A regular cell map is a companion of itself. (b) A map `D` with the comparison (c1) of
prices, such that `√U D` is regular at level one with the same weight, is a companion. For `d ≥ 5`
and `d = 3` only (a) is used. By `IsCompanion.transpose` both hold for the transposed maps. -/
def CompanionInstances.Stmt : Prop :=
  ∀ (d : ℕ) (c : ℝ), 1 ≤ d → 1 ≤ c → ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c H A →
      IsCompanion U c' H A A ∧
      ∀ D : CellMap d n, IsRegularCellMap 1 c H (√U • D) →
        (∀ v k : Terminal d n → ℝ, IsZeroTotal k → price D v k ≤ c * √U * price A v k) →
          IsCompanion U c' H A D

end HDHC
