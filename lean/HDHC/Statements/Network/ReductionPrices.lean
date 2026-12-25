module

public import HDHC.Defs.Network.Class

/-!
# Comparison of the prices after one change of contrast
-/

@[expose] public section

namespace HDHC

/-- (4.3): let `P = √W Λ_W` and `T = √U Λ_U` satisfy the comparison (14), `1 ≤ U < W`. With
`s = √(W/U)`, the energies compare with the constant `128 s` and the prices with `2000 s`, in both
directions. The networks live on any finite set, and no other property of the class is used. -/
def ReductionPrices.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (U W : ℝ), 1 ≤ U → U < W → ∀ ΛU ΛW : Matrix X X ℝ,
    IsNetwork ΛU → IsIrreducible ΛU → IsNetwork ΛW → IsIrreducible ΛW →
    (∀ z f : X → ℝ, 0 ≤ 32 * energy (√W • ΛW) z + energy (√U • ΛU) f +
      pairing (√U • ΛU) z f + √U / √W * pairing (√W • ΛW) f z) →
    (∀ f : X → ℝ, energy ΛU f ≤ 128 * √(W / U) * energy ΛW f ∧
      energy ΛW f ≤ 128 * √(W / U) * energy ΛU f) ∧
    (∀ z f : X → ℝ, |pairing ΛU z f + pairing ΛW f z| ≤
      12 * √(√(W / U)) * √(energy ΛW z * energy ΛU f)) ∧
    ∀ f h : X → ℝ, IsZeroTotal h →
      price ΛU f h ≤ 2000 * √(W / U) * price ΛW f h ∧
      price ΛW f h ≤ 2000 * √(W / U) * price ΛU f h

end HDHC
