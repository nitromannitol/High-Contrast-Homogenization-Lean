import HDHCPlane.Defs.Rate

/-!
# Lemma `l:exp`: inequalities between the exponents

Inputs: none. Proved in `Proofs`.
-/

namespace HDHC.Plane

/-- S25, `l:exp`, with `ν = κ/2`, `μ = κ/160`, `ς = α ν + μ` and `N = ⌈2/ν⌉`. -/
def Exponents.Stmt : Prop :=
  ∀ κ α : ℝ, 0 < κ → κ ≤ 1 / 4 → κ ≤ α → α ≤ 3 / 5 →
    0 < expShort κ α ∧ expShort κ α < κ / 2 ∧ 3 / 8 * (κ / 2) ≤ κ / 2 - expShort κ α ∧
    α + κ / 160 ≤ (1 - κ / 2) * (α + κ / 2) ∧
    α + κ / 160 ≤ 99 / 100 * (κ / 2 - expShort κ α) + α * (1 - expShort κ α) ∧
    α + κ / 160 ≤ expShort κ α + α * (1 - κ / 2) ∧
    α + κ / 160 ≤ ⌈2 / (κ / 2)⌉₊ * (κ / 2 - expShort κ α) ∧
    α + κ / 160 ≤ 2 * (1 - κ / 2)

end HDHC.Plane
