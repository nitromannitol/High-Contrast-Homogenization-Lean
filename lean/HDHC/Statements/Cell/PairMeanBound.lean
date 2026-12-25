module

public import HDHC.Defs.Cell.Patch

/-!
# (3.1): the mean of a compatible pair
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.1), squared: `|∫_{Q'} X|² ≤ ρ H r^{-γ} |Q'| ∫_{Q'} |X|²_𝓜` for a compatible pair on a triadic
descendant `Q'` of side `r` of a cell with (2.1). The integrals exist. -/
def PairMeanBound.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (γ ρ H : ℝ) (Q : Cube d) (a : CoeffSpace d), 0 < Q.side →
    HasDescendantBound γ ρ H Q a → ∀ Q' : Cube d, IsTriadicDescendant Q Q' →
      ∀ X : Vec d → BlockVec d, IsCompatiblePair Q'.toSet X →
        IntegrableOn X Q'.toSet ∧ IntegrableOn (fun x => pairEnergy (a.field x) (X x)) Q'.toSet ∧
        vecNormSq (∫ x in Q'.toSet, X x).1 + vecNormSq (∫ x in Q'.toSet, X x).2 ≤
          ρ * H * Q'.side ^ (-γ) * Q'.side ^ d *
            ∫ x in Q'.toSet, pairEnergy (a.field x) (X x)

end HDHC
