module

public import HDHC.Defs.Network.Reduction

/-!
# The linear conditions give the class and the comparison

Input.
-/

@[expose] public section

namespace HDHC

/-- A network `T` that satisfies (15) for all admissible data satisfies (10)-(12) at the scale `l`
with the constant `B₁`, and the comparison (14) with `P`. -/
def ReductionTestsSuffice.Stmt : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → ∀ (l t B₁ : ℝ), 1 ≤ l → 0 ≤ t → 1 ≤ B₁ →
    ∀ P T : CellMap d n, IsNetwork P → IsNetwork T →
      (∀ (m : ℕ) (D : ReductionTest d n m), D.IsAdmissible (B₁ * l)⁻¹ →
        0 ≤ D.load T + D.bias P t B₁⁻¹) →
      IsTestRegular l B₁ T ∧
      ∀ z f : Terminal d n → ℝ,
        0 ≤ 32 * energy P z + energy T f + pairing T z f + t * pairing P f z

end HDHC
