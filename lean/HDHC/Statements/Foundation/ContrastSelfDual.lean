module

public import HDHC.Defs.Foundation

/-!
# The forms `G_V` have contrast one

Θ-form.
-/

@[expose] public section

namespace HDHC

/-- If `G(p, q) = p · T p + |q - K p|²_{T⁻¹}` with `T` symmetric positive definite and `K` skew,
then `Θ(G) = 1`. -/
def ContrastSelfDual.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (G : BlockMat d) (T K : Mat d), IsSymmetricBlockMat G → T.PosDef →
    IsSkewMat K →
    (∀ p q : Vec d, blockForm G (p, q) = vecDot p (matVecMul T p) +
      vecDot (q - matVecMul K p) (matVecMul T⁻¹ (q - matVecMul K p))) →
      BlockPosDef G ∧ blockContrast G = 1

end HDHC
