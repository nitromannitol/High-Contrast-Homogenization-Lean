module

public import HDHC.Defs.Cell.RefinedNodes
public import HDHC.Defs.Network.Facts

/-!
# (4.3) with a general constant

(4.3), with `C₀` in place of 32; Proposition `c:p4.1i`, Step 1, *The comparison*.
-/

@[expose] public section

namespace HDHC

/-- `ReductionPrices.Stmt` with a constant `C₀ ≥ 32` in place of 32: if `P = √W Λ_W` and `T = √U
Λ_U` satisfy `C₀ E_P(z) + E_T(f) + ⟨z, T f⟩ + √(U/W) ⟨f, P z⟩ ≥ 0`, then (4.3) holds with the
constant `64 C₀`. -/
def ComparisonPrices.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C₀ U W : ℝ), 32 ≤ C₀ → 1 ≤ U → U < W → ∀ ΛU ΛW : Matrix X X ℝ,
    IsNetwork ΛU → IsIrreducible ΛU → IsNetwork ΛW → IsIrreducible ΛW →
    (∀ z f : X → ℝ, 0 ≤ C₀ * energy (√W • ΛW) z + energy (√U • ΛU) f +
      pairing (√U • ΛU) z f + √U / √W * pairing (√W • ΛW) f z) →
      IsCompared (64 * C₀) U W ΛU ΛW

end HDHC
