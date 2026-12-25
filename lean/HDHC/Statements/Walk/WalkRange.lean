module

public import HDHC.Defs.Walk.Space
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The range of the walk in a network field
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.5) for the walk in a network field with a speed mass, for `q` successive lifetimes. The first
constant depends on `d`, `q` and the moment `j` only. In the second bound the starts are summed with
the mass. The reversed walk is covered, since `IsSpeedMass` and `IsNetworkField` are symmetric. -/
def WalkRange.Stmt : Prop :=
  ∀ (d q : ℕ), 1 ≤ d →
    (∀ j : ℕ, ∃ c : ℝ, ∀ (n k : ℕ) (U κ₀ c₁ c₂ : ℝ) (A : (Fin d → ℤ) → CellMap d n)
      (H : (Fin d → ℤ) → ℝ) (m : Contact d n → ℝ),
      IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m → ∀ t : ℝ, 1 ≤ t → ∀ x,
        (fieldWalk κ₀ A m t).lexpectLifetimes q x (fun l =>
          ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
            Metric.diam (WalkPath.visited Prod.fst x l)) ^ j)) ≤ ENNReal.ofReal (c * t ^ j)) ∧
    ∀ (c₁ : ℝ) (k : ℕ), 1 ≤ c₁ → ∃ (c : ℝ) (k' : ℕ), 1 ≤ c ∧
      ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
        (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₁ k A H m →
        ∀ t : ℝ, 1 ≤ t → ∀ (z : Fin d → ℤ) (h : ℝ), WeightBound H k' z h →
          ∑' x, ENNReal.ofReal (m x) * (fieldWalk κ₀ A m t).lexpectLifetimes q x
              ({l | z ∈ WalkPath.visited Prod.fst x l}.indicator 1) ≤
            ENNReal.ofReal (c * t * h ^ c)

end HDHC
