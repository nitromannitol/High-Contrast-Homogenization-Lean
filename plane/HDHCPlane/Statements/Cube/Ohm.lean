import HDHC.Defs.Linear

/-!
# Lemma `l:ohm`

It is a statement on one matrix, in every dimension.

Inputs: none (matrix algebra).
-/

namespace HDHC.Plane

/-- S2, `l:ohm`. Let `E` be a symmetric positive definite block matrix, `G` a symmetric positive
definite matrix and `δ ≥ 0`. If `(E[(p, G p)] - 2 p · G p) + (E[(p, -G p)] - 2 p · G p) ≤ 2 δ p · G
p` for every `p`, then `√Θ(E) ≤ 1 + δ/2`. For `E = 𝔼 A(Q_L; 𝐚)` the two terms on the left are
`𝓔_𝐚(p, G p)` and `𝓔_{𝐚ᵀ}(p, G p)` by (e:pl.ohm) and `TransposedLaw.Stmt`. -/
def Ohm.Stmt : Prop :=
  ∀ (d : ℕ) (E : BlockMat d) (G : Mat d) (δ : ℝ), IsSymmetricBlockMat E → BlockPosDef E →
    G.PosDef → 0 ≤ δ →
    (∀ p : Vec d, (blockForm E (p, matVecMul G p) - 2 * vecDot p (matVecMul G p)) +
      (blockForm E (p, -matVecMul G p) - 2 * vecDot p (matVecMul G p)) ≤
        2 * δ * vecDot p (matVecMul G p)) →
      √(blockContrast E) ≤ 1 + δ / 2

end HDHC.Plane
