module

public import HDHC.Defs.Walk.Chain

/-!
# Moments of the number of visited cells, for an abstract family of plates

The geometry enters only through the functions `h_z`: they are one on `P_z = {cell = z}`, at most
`c₀` of them are not zero at a given terminal, and `2 Σ_z Γ(h_z) ≤ m`, which is (M2) of D5.5.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- (5.5), moments: all moments of `|𝓡|` for `q` lifetimes, with a constant that depends only on
`c₀`, on `q` and on the moment. -/
def VisitedCellsMoments.Stmt : Prop :=
  ∀ (c₀ : ℝ) (q k : ℕ), ∃ C : ℝ,
    ∀ (ι V I : Type) [Countable ι] [Countable V] [Countable I] (W : KilledWalk ι V),
      W.IsAdmissible → 1 ≤ W.time →
      ∀ (cell : V → I) (h : I → V → ℝ), IsPlateFamily W cell h c₀ → ∀ x,
        W.lexpectLifetimes q x (fun l => ((WalkPath.visited cell x l).ncard : ℝ≥0∞) ^ k) ≤
          ENNReal.ofReal (C * W.time ^ k)

end HDHC
