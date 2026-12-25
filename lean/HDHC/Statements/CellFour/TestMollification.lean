module

public import HDHC.Defs.Cell.RefinedTests
public import HDHC.Defs.Cell.RefinedFields

/-!
# Smooth approximation of the tests

Proposition `c:p3.2`, Step 0 (not in the source).
-/

@[expose] public section

namespace HDHC

/-- Voltage gradients with (3.9) are approximated by smooth ones with (3.9), with `(1 + η) β` and
`M + η` in place of `β` and `M` and the same Lipschitz constant, uniformly on bounded sets of
voltages. -/
def TestMollification.Stmt : Prop :=
  ∀ (d b N m : ℕ) (β L M : ℝ) (ζ : InnerNode d b N → Volt m) (u : ℕ → Vec d → Volt m → Volt m),
    0 ≤ β → 0 ≤ L → 0 ≤ M → IsLayeredTest β L M ζ u → ∀ η r : ℝ, 0 < η →
      ∃ u' : ℕ → Vec d → Volt m → Volt m, (∀ j ≤ N, IsSmoothMap (u' j)) ∧
        IsLayeredTest ((1 + η) * β) L (M + η) ζ u' ∧
        ∀ j ≤ N, ∀ x ∈ closedCell d, ∀ a, ‖a‖ ≤ r → ‖u' j x a - u j x a‖ ≤ η

end HDHC
