module

public import HDHC.Defs.Network.Reduction

/-!
# No separating datum exists

Input.
-/

@[expose] public section

namespace HDHC

/-- Let `P` satisfy (10)-(12) at the scale `ρ` with the constant `B`. If the part of (15) with `T`
is nonpositive on every permutation network, for one admissible datum with the constant `B₁ = C₁
B²` at the scale `l < ρ`, then the part without `T` is nonnegative. The constant `C₁` depends on
`d` only. -/
def ReductionNoObstruction.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (n : ℕ) (l ρ B : ℝ), 1 ≤ l → l < ρ → 1 ≤ B →
      ∀ P : CellMap d n, IsTestRegular ρ B P →
        ∀ (m : ℕ) (D : ReductionTest d n m), D.IsAdmissible (C₁ * B ^ 2 * l)⁻¹ →
          (∀ σ : Equiv.Perm (Terminal d n), D.load (permNetwork σ) ≤ 0) →
            0 ≤ D.bias P (l / ρ) (C₁ * B ^ 2)⁻¹

end HDHC
