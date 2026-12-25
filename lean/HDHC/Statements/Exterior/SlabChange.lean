module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The change of the primed observation
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E47b, (11.7). For two arrays outside a null set that differ only on a finite set `s` of cells,
`|F'(X) - F'(X')| ≤ A √U Σ_{z ∈ s} √(a_z(X) b_z(X'))`. The normalizations `V_t` and `V_t⁻¹` of `a`
and `b` cancel, and larger `k`, `w` make the right side larger. It is `ChangeEstimateDatum` for the
set of cells near `s`, outside of which the modified maps and masses agree. -/
def SlabChange.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' : ℕ), 1 ≤ c → ∃ (k₀ : ℕ) (A : ℝ), 0 ≤ A ∧
    ∀ (k : ℕ) (w : ℝ), k₀ ≤ k → A ≤ w →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ C : ThinCut D, IsCut c k' C →
        ∃ good : Set C.Input, (∀ᵐ X ∂C.law, X ∈ good) ∧
          ∀ X ∈ good, ∀ X' ∈ good, ∀ s : Finset (D.CutIndex C.lam C.r₀),
            (∀ z ∉ s, X z = X' z) → ENNReal.ofReal |C.value X - C.value X'| ≤
              ENNReal.ofReal (A * √D.F.U) *
                ∑ z ∈ s, (C.costPart k w X z.1 * C.energyPart k w X' z.1) ^ (1 / 2 : ℝ)

end HDHC
