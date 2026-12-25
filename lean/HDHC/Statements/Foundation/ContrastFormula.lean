module

public import HDHC.Defs.Foundation

/-!
# The contrast as a minimum over loads

Θ-form.
-/

@[expose] public section

namespace HDHC

/-- `Θ(E) = min_{Hᵀ = -H} sup_{p ≠ 0} E(p, H p) · min_{p · q = 1} E(0, q)`. The minimum over `H` is
attained, the supremum is finite, and the inner minimum is attained. -/
def ContrastFormula.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (E : BlockMat d), IsSymmetricBlockMat E → BlockPosDef E →
    (∀ p : Vec d, p ≠ 0 → ∃ m : ℝ,
      IsLeast {t | ∃ q : Vec d, vecDot p q = 1 ∧ t = blockForm E (0, q)} m ∧
      m = (vecDot p (matVecMul E.lowerRight⁻¹ p))⁻¹) ∧
    (∀ H : Mat d, BddAbove {t | ∃ p : Vec d, p ≠ 0 ∧ t = blockForm E (p, matVecMul H p) *
      sInf {s | ∃ q : Vec d, vecDot p q = 1 ∧ s = blockForm E (0, q)}}) ∧
    IsLeast {θ | ∃ H : Mat d, IsSkewMat H ∧
      θ = sSup {t | ∃ p : Vec d, p ≠ 0 ∧ t = blockForm E (p, matVecMul H p) *
        sInf {s | ∃ q : Vec d, vecDot p q = 1 ∧ s = blockForm E (0, q)}}} (blockContrast E)

end HDHC
