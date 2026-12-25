module

public import HDHC.Defs.Foundation

/-!
# The weights `H_C` are local and stationary
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- `H_Q` is measurable for the σ-field of the restriction of the field to the open cube `Q`, and
`H_{C_z}(𝐚) = H_{C_0}(𝐚(· + z))`. -/
def CellWeightLocal.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (E₀ : BlockMat d) (γ : ℝ),
    (∀ Q : Cube d, 0 < Q.side → Measurable[coeffSigma d Q.toSet] (cellWeight E₀ γ Q)) ∧
    ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      cellWeight E₀ γ (unitCell z) a = cellWeight E₀ γ (unitCell 0) (translateCoeff z a)

end HDHC
