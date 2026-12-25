import HDHCPlane.Defs.Data

/-!
# Lemma `l:abar`: the homogenized matrix

It is a statement on one sample.

Inputs: CorrectorEnergy, ProductCube, DualCube, GoodSymmetry.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S13, `l:abar`. Let `𝐚` and `𝐚ᵀ` both have correctors in the sense of `p:input`, with the
matrices `ā`, `ā*` and the radii `𝒳`, `𝒳*`, and let `Q_{3^i}` be `2 √Π`-good for `𝐚` if `3^i ≥ 𝒳`.
Then `ā* = āᵀ`, `s̄ ≥ C⁻¹ Π^{-1/2} I` and `|ā| ≤ C Π^{1/2}` with `C = C(γ)`: it does not depend on
`κ` or on the constant of `p:input`. -/
def HomogenizedMatrix.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (κ C₀ Pi : ℝ), 0 < κ → 1 ≤ Pi →
      ∀ (a : CoeffSpace 2) (abar abar' : Mat 2) (X X' : ℝ) (φ φ' : Potential),
        (symmPart abar).PosDef → (symmPart abar').PosDef →
        IsCorrector κ C₀ abar X φ a → IsCorrector κ C₀ abar' X' φ' (transposeCoeff a) →
        (∀ i : ℤ, X ≤ (3 : ℝ) ^ i → IsGood γ (2 * √Pi) (latticeCube 0 i) a) →
          abar' = abar.transpose ∧
          (∀ x : Vec 2, C⁻¹ * (√Pi)⁻¹ * vecNormSq x ≤ vecDot x (matVecMul (symmPart abar) x)) ∧
          opNorm abar ≤ C * √Pi

end HDHC.Plane
