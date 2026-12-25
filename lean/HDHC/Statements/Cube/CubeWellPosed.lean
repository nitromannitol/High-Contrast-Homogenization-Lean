module

public import HDHC.Defs.Cube.Basic

/-!
# The finite cube problem

Node D2.8-wp.
-/

@[expose] public section

namespace HDHC

/-- For irreducible networks on the cells of a nonempty finite set `F`, for instance a cube, and
every load `b`: the flat pair is admissible, the minimum in `M_{Λ,L}[b]` is attained, and `M_{Λ,L}`
is the form of its matrix, which is symmetric and positive definite. If `𝒬_C ≤ t 𝒬'_C` on every
cell, then `M ≤ t M'`. -/
def CubeWellPosed.Stmt : Prop :=
  ∀ (d n : ℕ) [NeZero d] (F : Finset (Fin d → ℤ)), F.Nonempty →
    (∀ b : BlockVec d,
      IsAdmissiblePair (n := n) F b (flatVolt b.1) fun _ => flatCurrent b.2) ∧
    ∀ Λ : (Fin d → ℤ) → CellMap d n, (∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) →
      (∀ b : BlockVec d, IsLeast (admissiblePrices Λ F b) (cubePrice Λ F b)) ∧
      (∀ b : BlockVec d, blockForm (cubeMatrix Λ F) b = cubePrice Λ F b) ∧
      IsSymmetricBlockMat (cubeMatrix Λ F) ∧ BlockPosDef (cubeMatrix Λ F) ∧
      ∀ (Λ' : (Fin d → ℤ) → CellMap d n) (t : ℝ), 0 ≤ t →
        (∀ z ∈ F, IsNetwork (Λ' z) ∧ IsIrreducible (Λ' z)) →
        (∀ z ∈ F, ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
          price (Λ z) f h ≤ t * price (Λ' z) f h) →
            ∀ b : BlockVec d, cubePrice Λ F b ≤ t * cubePrice Λ' F b

end HDHC
