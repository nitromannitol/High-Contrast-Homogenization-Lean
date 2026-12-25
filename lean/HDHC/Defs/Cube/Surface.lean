module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Foundation
public import HDHC.Defs.Assumptions
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The surface estimate

The estimate is stated in the units of Section 2, for the image of the law under
`𝐚 ↦ λ₀ (𝐚 - H₀)`, with `R = 4 Π`. A stationary rule is one function `rule` of the field, which
depends on the field in the unit cell at the origin; the map of `C_z` is its value at the field
translated by `z`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-- The law of the field in the units of Section 2. -/
def normalizedLaw (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (H₀ : Mat d)
    (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀) : Measure (CoeffSpace d) :=
  P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1)

/-- The maps of all cells, for a rule given at the cell at the origin. -/
def cellField (rule : CoeffSpace d → CellMap d n) (a : CoeffSpace d) :
    (Fin d → ℤ) → CellMap d n := fun z => rule (translateCoeff z a)

/-- The matrix `𝔼 M_{Λ,L}`, entry by entry. It is meaningful if the entries are integrable. -/
def meanCubeMatrix (P : Measure (CoeffSpace d))
    (Λ : CoeffSpace d → (Fin d → ℤ) → CellMap d n) (F : Finset (Fin d → ℤ)) : BlockMat d :=
  blockMatOf fun α β => ∫ a, blockMatEntry (cubeMatrix (Λ a) F) α β ∂P

/-- `G(p, q) = p · T p + |q - K p|²_{T⁻¹}` with `T` symmetric positive definite and `K` skew. -/
def IsSelfDualForm (G : BlockMat d) : Prop :=
  IsSymmetricBlockMat G ∧ ∃ T K : Mat d, T.PosDef ∧ IsSkewMat K ∧
    ∀ p q : Vec d, blockForm G (p, q) = vecDot p (matVecMul T p) +
      vecDot (q - matVecMul K p) (matVecMul T⁻¹ (q - matVecMul K p))

/-- The conclusion of Proposition 2.3 for one law `P` in normalized units, one mesh and one level
`V ≤ R`: the maps at level `V` are given by `rule`, and `G` is the deterministic form `G_V`. The
exponent `ξ` is one in (2.5). -/
structure IsSurfaceChoice (P : Measure (CoeffSpace d)) (R V ξ C : ℝ)
    (rule : CoeffSpace d → CellMap d n) (G : BlockMat d) : Prop where
  /-- The map of a cell is a measurable function of the field in the open cell. -/
  measurable : Measurable[coeffSigma d (unitCell 0).toSet] rule
  isNetwork : ∀ᵐ a ∂P, ∀ z, IsNetwork (cellField rule a z) ∧ IsIrreducible (cellField rule a z)
  /-- At the top level the maps are the Robin maps. -/
  top : V = R → ∀ᵐ a ∂P, ∀ z, IsCellRobinMap a.field z (cellField rule a z)
  /-- First part of (2.5): `𝒬_R ≤ C √(R/V) 𝒬_V` on every zero-total pair, without a weight. -/
  price_le : ∀ᵐ a ∂P, ∀ (z : Fin d → ℤ) (Λ : CellMap d n), IsCellRobinMap a.field z Λ →
    ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
      price Λ f h ≤ C * √(R / V) * price (cellField rule a z) f h
  isSelfDual : IsSelfDualForm G
  integrable : ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L → ∀ α β : BlockCoord d,
    Integrable (fun a => blockMatEntry (cubeMatrix (cellField rule a) (cubeCells z₀ L)) α β) P
  /-- Second part of (2.5): `𝔼 M_{V,L} ≤ (1 + C V^ξ / L) G_V` for every cube of `L^d` cells. -/
  mean_le : ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L → ∀ b : BlockVec d,
    blockForm (meanCubeMatrix P (cellField rule) (cubeCells z₀ L)) b ≤
      (1 + C * V ^ ξ / L) * blockForm G b

/-- Proposition 2.3 in dimension `d` with the exponent `ξ`. The constant `C ≤ (2K)^{C₀}` is chosen
before the law. The bound `n₀` for the mesh may depend on the law and on `V`, but not on `L`; the
rule and `G` may depend on the mesh, but not on `L`. -/
def SurfaceEstimate (d : ℕ) (γ ξ : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∃ C : ℝ, 1 ≤ C ∧ C ≤ (2 * K) ^ C₀ ∧
    ∀ (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
      SatisfiesP123 P E₀ γ K Ψ S →
        ∀ (H₀ : Mat d) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀) (V : ℝ),
          1 ≤ V → V ≤ 4 * referenceContrast E₀ →
            ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
              ∃ (rule : CoeffSpace d → CellMap d n) (G : BlockMat d),
                IsSurfaceChoice (normalizedLaw P E₀ H₀ hH₀ ht) (4 * referenceContrast E₀) V ξ C
                  rule G

end

end HDHC
