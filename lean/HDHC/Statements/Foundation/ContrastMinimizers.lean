module

public import HDHC.Defs.Foundation

/-!
# The minima in (1.3) are attained
-/

@[expose] public section

namespace HDHC

/-- For a symmetric positive definite `E` both minima over skew matrices in (1.3) are attained, and
`Λ₀`, `‖N₀⁻¹‖`, `Π` and the factor `(‖N₀⁻¹‖ / Λ₀)^{1/2}` are positive. -/
def ContrastMinimizers.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (E : BlockMat d), IsSymmetricBlockMat E → BlockPosDef E →
    (∃ H : Mat d, IsReferenceMinimizer E H) ∧
    (∃ H : Mat d, IsSkewMat H ∧
      opNorm (psdSqrt E.lowerRight * skewShift E H * psdSqrt E.lowerRight) = blockContrast E) ∧
    0 < referenceLambda E ∧ 0 < opNorm E.lowerRight ∧ 0 < referenceContrast E ∧
    0 < balanceFactor E

end HDHC
