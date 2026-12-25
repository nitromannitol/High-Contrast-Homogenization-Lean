module

public import HDHC.Defs.Foundation
public import Mathlib.Data.Int.Interval

/-!
# Subadditivity over the unit cells of `Q_L`
-/

@[expose] public section

namespace HDHC

/-- For odd `L = 2 l + 1`, `A(Q_L)` is at most the average of `A(C_z)` over the `L^d` unit cells
`C_z`, `|z_i| ≤ l`. -/
def ResponseCells.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffSpace d) (l : ℕ) (b : BlockVec d),
    responseForm (centeredCube d ((2 * l + 1 : ℕ) : ℝ)).toSet a.field b ≤
      (((2 * l + 1 : ℕ) : ℝ) ^ d)⁻¹ *
        ∑ z ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(l : ℤ)) l,
          responseForm (unitCell z).toSet a.field b

end HDHC
