module

public import HDHC.Defs.Cube.Basic

/-!
# Translated and tiled cubes

Addition to node D2.8-wp; the second part is used, line 146.
-/

@[expose] public section

namespace HDHC

/-- The form does not depend on the position of the cube, except through the maps of its cells: a
translation adds a constant to the voltage of each cell. And `M` on a cube of side `m k` is at most
the average of `M` over its `m^d` cubes of side `k`, since pairs with the same load can be pasted.
-/
def CubeTiling.Stmt : Prop :=
  ∀ (d n : ℕ) [NeZero d] (z₀ : Fin d → ℤ) (Λ : (Fin d → ℤ) → CellMap d n) (b : BlockVec d),
    (∀ (w : Fin d → ℤ) (L : ℕ), 1 ≤ L →
      (∀ z ∈ cubeCells (z₀ + w) L, IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) →
        cubePrice (fun z => Λ (z + w)) (cubeCells z₀ L) b = cubePrice Λ (cubeCells (z₀ + w) L) b) ∧
    ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      (∀ z ∈ cubeCells z₀ (m * k), IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) →
        cubePrice Λ (cubeCells z₀ (m * k)) b ≤
          ((m : ℝ) ^ d)⁻¹ * ∑ w ∈ cubeCells 0 m,
            cubePrice Λ (cubeCells (z₀ + (k : ℤ) • w) k) b

end HDHC
