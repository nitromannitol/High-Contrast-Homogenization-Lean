module

public import HDHC.Defs.Foundation

/-!
# The contrasts are invariant under the change of units
-/

@[expose] public section

namespace HDHC

/-- If `E'[(p, q)] = t E[(p, t⁻¹ q + H p)]` with `t > 0` and `H` skew, then `E'` and `E` have the
same contrast and the same reference contrast. With `t = 1` this is the subtraction of `H`. -/
def ContrastRescaling.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (E E' : BlockMat d) (t : ℝ) (H : Mat d), 0 < t → IsSkewMat H →
    IsSymmetricBlockMat E → BlockPosDef E → IsSymmetricBlockMat E' →
    (∀ p q : Vec d, blockForm E' (p, q) = t * blockForm E (p, t⁻¹ • q + matVecMul H p)) →
      BlockPosDef E' ∧ blockContrast E' = blockContrast E ∧
        referenceContrast E' = referenceContrast E

end HDHC
