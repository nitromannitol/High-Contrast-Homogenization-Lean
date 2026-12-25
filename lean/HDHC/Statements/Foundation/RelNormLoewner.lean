module

public import HDHC.Defs.Foundation

/-!
# The norm in the definition of `H_C` as an inequality of forms
-/

@[expose] public section

namespace HDHC

/-- For symmetric `A ≥ 0`, symmetric positive definite `E` and `t ≥ 0`:
`‖E^{-1/2} A E^{-1/2}‖ ≤ t` exactly when `A ≤ t E`. -/
def RelNormLoewner.Stmt : Prop :=
  ∀ (d : ℕ) (A E : BlockMat d), IsSymmetricBlockMat A → (∀ b, 0 ≤ blockForm A b) →
    IsSymmetricBlockMat E → BlockPosDef E → ∀ t : ℝ, 0 ≤ t →
      (blockRelNorm A E ≤ t ↔ ∀ b : BlockVec d, blockForm A b ≤ t * blockForm E b)

end HDHC
