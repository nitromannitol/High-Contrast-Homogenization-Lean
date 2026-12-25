module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Reading one path
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E46 and E47a for a good cut. A procedure on the array outside the gaps reads the cells that
determine one lifetime of the reversed primed walk, started at a random terminal of `x₀ + 2 U^{2τ}
𝓑` and stopped at distance `U^15` from `x₀`; `Y` is the normalized mark of the path. Clause 1: cells
near a query are at distance at most `2 U^15`. Clause 2: `𝔼 Y² ≲ U^{3α}`. Clause 3: `𝔼[Y | X]` is
close to `F'`. Clause 4: a cell is near a query of its slab with probability at most `(2K)^C
U^{-1/2}` times a power of the weights near it. Inputs: `WalkRecordStart`, `WalkMark`, the hitting
bounds of (5.5), `PlainCosts`, `ThinScales`. -/
def PathRecord.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' : ℕ), 1 ≤ c → ∃ (k₀ : ℕ) (w₀ : ℝ), 0 ≤ w₀ ∧
    ∀ (r₀ r₁ k : ℕ) (w B δ : ℝ), 2 ≤ r₀ → k₀ ≤ k → w₀ ≤ w → 0 ≤ B → 0 < δ → ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ A ≤ D.F.U → ∀ C : ThinCut D,
        C.r₀ = r₀ → C.r₁ = r₁ → IsCut c k' C → IsGoodCut k w B δ C →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (_ : StandardBorelSpace Ξ) (ν : Measure Ξ)
          (P : Procedure Ξ fun _ : D.CutIndex C.lam C.r₀ => S)
          (Y : Record Ξ (fun _ : D.CutIndex C.lam C.r₀ => S) → ℝ),
          IsProbabilityMeasure ν ∧ P.StopsAE ν C.law ∧ Measurable Y ∧
          (∀ᵐ p ∂ν.prod C.law, ∀ z, ∀ z' ∈ (P.recordMap p).queried, C.near z z' →
            z.1 ∈ D.ball (2 * D.F.U ^ 15)) ∧
          ∫⁻ p, ENNReal.ofReal (Y (P.recordMap p) ^ 2) ∂ν.prod C.law ≤
            lossFactor D.K D.F.U A (2 * δ) * ENNReal.ofReal (D.F.U ^ (3 * Exterior.alp)) ∧
          ∫⁻ X, ENNReal.ofReal ((C.value X - ∫ ξ, Y (P.record ξ X) ∂ν) ^ 2) ∂C.law ≤
            ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (-1 : ℝ)) ∧
          ∀ z, ∀ᵐ X ∂C.law,
            ν {ξ | ∃ z' ∈ (P.record ξ X).queried, C.slab z' = C.slab z ∧ C.near z z'} ≤
              ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (-(1 / 2) : ℝ)) * C.localWeight k X z.1 ^ w

end HDHC
