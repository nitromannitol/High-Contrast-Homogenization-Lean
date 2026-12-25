module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Vectors, matrices, block forms and the two contrasts

A symmetric `2d × 2d` matrix `E` is carried by its four `d × d` blocks. The paper writes its form as
`p · B p + |q - M p|²_{N⁻¹}`, where `|x|²_P = x · P x`. Expanding,
* `lowerRight = N⁻¹`, `lowerLeft = - N⁻¹ M`, `upperLeft = B + Mᵀ N⁻¹ M`,
so `N⁻¹`, `M` and `B` are read off from the blocks. All norms are Euclidean operator norms.
-/

@[expose] public section

namespace HDHC

noncomputable section

variable {d : ℕ}

/-- The ambient space `ℝ^d`. Its Mathlib norm is the maximum norm; Euclidean lengths are
written with `vecDot`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The real `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- A load `b = (p, q)`, or the value `(g, j)` of a pair at a point. -/
abbrev BlockVec (d : ℕ) := Vec d × Vec d

/-- Coordinates of `ℝ^{2d}`: first those of `p`, then those of `q`. -/
abbrev BlockCoord (d : ℕ) := Sum (Fin d) (Fin d)

/-- A `2d × 2d` matrix, carried by its four `d × d` blocks. -/
@[ext] structure BlockMat (d : ℕ) where
  upperLeft : Mat d
  upperRight : Mat d
  lowerLeft : Mat d
  lowerRight : Mat d

/-- The Euclidean inner product `x · y`. -/
def vecDot (x y : Vec d) : ℝ := ∑ i, x i * y i

/-- The squared Euclidean length `|x|²`. -/
def vecNormSq (x : Vec d) : ℝ := vecDot x x

/-- The product `A x`. -/
def matVecMul (A : Mat d) (x : Vec d) : Vec d := fun i => ∑ j, A i j * x j

/-- The symmetric part `s` of `𝐚 = s + k`. -/
def symmPart (A : Mat d) : Mat d := fun i j => (A i j + A j i) / 2

/-- The skew part `k` of `𝐚 = s + k`. -/
def skewPart (A : Mat d) : Mat d := fun i j => (A i j - A j i) / 2

/-- `Hᵀ = -H`. -/
def IsSkewMat (H : Mat d) : Prop := H.transpose = -H

/-- The Euclidean operator norm of a matrix. -/
def opNorm (A : Mat d) : ℝ := ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The positive semidefinite square root of a positive semidefinite matrix. (Mathlib's
continuous functional calculus; the value is zero for other matrices, which no statement uses.) -/
def psdSqrt (A : Mat d) : Mat d := CFC.sqrt A

/-- The inner product of `ℝ^{2d}`. -/
def blockVecDot (X Y : BlockVec d) : ℝ := vecDot X.1 Y.1 + vecDot X.2 Y.2

/-- The product of a block matrix and a vector of `ℝ^{2d}`. -/
def blockMatVecMul (A : BlockMat d) (X : BlockVec d) : BlockVec d :=
  (matVecMul A.upperLeft X.1 + matVecMul A.upperRight X.2,
    matVecMul A.lowerLeft X.1 + matVecMul A.lowerRight X.2)

/-- The quadratic form `E[b] = b · E b`. -/
def blockForm (E : BlockMat d) (b : BlockVec d) : ℝ := blockVecDot b (blockMatVecMul E b)

/-- The entries of a block matrix. -/
def blockMatEntry (A : BlockMat d) : BlockCoord d → BlockCoord d → ℝ
  | Sum.inl i, Sum.inl j => A.upperLeft i j
  | Sum.inl i, Sum.inr j => A.upperRight i j
  | Sum.inr i, Sum.inl j => A.lowerLeft i j
  | Sum.inr i, Sum.inr j => A.lowerRight i j

/-- The block matrix with given entries. -/
def blockMatOf (f : BlockCoord d → BlockCoord d → ℝ) : BlockMat d where
  upperLeft := fun i j => f (Sum.inl i) (Sum.inl j)
  upperRight := fun i j => f (Sum.inl i) (Sum.inr j)
  lowerLeft := fun i j => f (Sum.inr i) (Sum.inl j)
  lowerRight := fun i j => f (Sum.inr i) (Sum.inr j)

/-- The standard basis of `ℝ^{2d}`. -/
def blockBasis : BlockCoord d → BlockVec d
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr i => (0, Pi.single i 1)

/-- The multiple `c E`. -/
def blockScale (c : ℝ) (A : BlockMat d) : BlockMat d where
  upperLeft := c • A.upperLeft
  upperRight := c • A.upperRight
  lowerLeft := c • A.lowerLeft
  lowerRight := c • A.lowerRight

/-- Symmetry of a `2d × 2d` matrix. -/
def IsSymmetricBlockMat (A : BlockMat d) : Prop :=
  ∀ α β : BlockCoord d, blockMatEntry A α β = blockMatEntry A β α

/-- Positivity of the quadratic form off zero. -/
def BlockPosDef (A : BlockMat d) : Prop := ∀ b : BlockVec d, b ≠ 0 → 0 < blockForm A b

/-- The order of symmetric matrices, `A ≤ B`: the order of the quadratic forms. -/
def BlockMatLoewnerLE (A B : BlockMat d) : Prop := ∀ b : BlockVec d, blockForm A b ≤ blockForm B b

/-- The block `M` of `p · B p + |q - M p|²_{N⁻¹}`: `M = - N (lower left)`. -/
def schurM (E : BlockMat d) : Mat d := -(E.lowerRight⁻¹ * E.lowerLeft)

/-- The block `B` of `p · B p + |q - M p|²_{N⁻¹}`: `B = (upper left) - Mᵀ N⁻¹ M`. -/
def schurB (E : BlockMat d) : Mat d :=
  E.upperLeft - (schurM E).transpose * E.lowerRight * schurM E

/-- The matrix `B + (M - H)ᵀ N⁻¹ (M - H)` of (1.3). -/
def skewShift (E : BlockMat d) (H : Mat d) : Mat d :=
  schurB E + (schurM E - H).transpose * E.lowerRight * (schurM E - H)

/-- `Λ₀ = min_{Hᵀ = -H} ‖B₀ + (M₀ - H)ᵀ N₀⁻¹ (M₀ - H)‖`, first line of (1.3). -/
def referenceLambda (E : BlockMat d) : ℝ :=
  sInf {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧ t = opNorm (skewShift E H)}

/-- The reference contrast `Π = Λ₀ ‖N₀⁻¹‖`, second line of (1.3). -/
def referenceContrast (E : BlockMat d) : ℝ := referenceLambda E * opNorm E.lowerRight

/-- The contrast of a positive definite block form, third line of (1.3): `min_{Hᵀ = -H} ‖N^{-1/2} [B
+ (M - H)ᵀ N⁻¹ (M - H)] N^{-1/2}‖`. -/
def blockContrast (E : BlockMat d) : ℝ :=
  sInf {t : ℝ | ∃ H : Mat d, IsSkewMat H ∧
    t = opNorm (psdSqrt E.lowerRight * skewShift E H * psdSqrt E.lowerRight)}

end

end HDHC
