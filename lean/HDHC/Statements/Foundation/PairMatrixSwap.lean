module

public import HDHC.Defs.Foundation

/-!
# `𝓜 𝕁 𝓜 = 𝕁`
-/

@[expose] public section

namespace HDHC

/-- For a matrix `A = s + k` with `s` positive definite: `𝓜` is symmetric with form `|X|²_𝓜`,
`𝓜 𝕁 𝓜 = 𝕁`, and hence `|𝕁 𝓜 X|_𝓜 = |X|_𝓜` and `(X · 𝕁 Y)² ≤ |X|²_𝓜 |Y|²_𝓜`. -/
def PairMatrixSwap.Stmt : Prop :=
  ∀ (d : ℕ) (A : Mat d), (∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ)) →
    ∀ X Y : BlockVec d,
      blockVecDot X (pairImage A Y) = pairBilin A X Y ∧
      pairBilin A X Y = pairBilin A Y X ∧
      pairBilin A X X = pairEnergy A X ∧
      pairImage A (swapPair (pairImage A X)) = swapPair X ∧
      pairEnergy A (swapPair (pairImage A X)) = pairEnergy A X ∧
      blockVecDot X (swapPair Y) ^ 2 ≤ pairEnergy A X * pairEnergy A Y

end HDHC
