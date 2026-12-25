module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# A good phase
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E45, for one phase. The width `r₁` of the collars is chosen after the width `r₀` of the gaps,
the enlargement `k` and the power `w`. If it is large enough, there is a phase `λ ∈ [0, b̂)` such
that every cut with this phase has the properties (11.2): the sums over the gaps and collars of the
costs and energies, and of the squares for `F₀ - F'`, have means without `λ`, and each cell is in
the gaps and collars with probability at most `C / b̂` for a uniform `λ` in this interval. The
range is needed in `SlabCosts`: for a far phase (11.2) is trivial, but the planes do not cut the
near set. So one `λ` is good for the three sums, also with a power `w` of the maximal weight, which
has all moments up to a loss. -/
def GoodPhase.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' : ℕ), 1 ≤ c →
    ∀ (r₀ k : ℕ) (w : ℝ), 2 ≤ r₀ → k ≤ r₀ → 0 ≤ w → ∃ R₁ : ℕ, ∀ r₁ : ℕ, R₁ ≤ r₁ →
    ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ B ≤ D.F.U →
        ∃ lam : ℝ, 0 ≤ lam ∧ lam < D.spacing ∧ ∀ C : ThinCut D,
          C.lam = lam → C.r₀ = r₀ → C.r₁ = r₁ → IsCut c k' C → IsGoodCut k w B δ C

end HDHC
