import HDHC.Bridge.Cubes
import HDHCPlane.Defs.Basic
import Homogenization.Book.Ch02.MultiscaleEllipticity

/-!
# Lemma `l:ell`: goodness and the ellipticity constants of the library

The constants `Λ_{s,q}`, `λ_{s,q}` are those of `CoarseGraining`,
`Homogenization/Book/Ch02/MultiscaleEllipticity.lean:180-220`. They are defined for a family of
fields on the triadic cubes; here it is a family that agrees with the sample almost everywhere.

Inputs: Cubes bridge, geometric series.
-/

open MeasureTheory

namespace HDHC.Plane

/-- G, `l:ell`. If the triadic cube `Q` is `Λ`-good for `𝐚` and `s > γ/2`, then for `1 ≤ p < ∞`
`Λ_{s,p}(Q), λ_{s,p}(Q)⁻¹ ≤ ((1 - 3^{-sp}) / (1 - 3^{-(s - γ/2) p}))^{2/p} Λ`, and
`Λ_{s,∞}(Q), λ_{s,∞}(Q)⁻¹ ≤ Λ`. For `s = (1+γ)/4` and `p = 1` the factor depends on `γ` only. -/
def GoodEllipticity.Stmt : Prop :=
  ∀ (γ Λ : ℝ) (Q : Homogenization.TriadicCube 2) (a : CoeffSpace 2)
    (A : Homogenization.Book.Ch02.TriadicCoeffFamily 2), 0 ≤ γ → γ < 1 →
    (∀ R : Homogenization.TriadicCube 2,
      (A.coeffOn R).toCoeffField =ᵐ[volume.restrict (Homogenization.openCubeSet R)] a.field) →
    IsGood γ Λ (Cube.ofLib Q) a → ∀ s : ℝ, γ / 2 < s →
      (∀ p : ℝ, 1 ≤ p →
        Homogenization.Book.Ch02.LambdaSqFinite Q s p A ≤
          ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) ^ (2 / p) * Λ ∧
        (Homogenization.Book.Ch02.lambdaSqFinite Q s p A)⁻¹ ≤
          ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) ^ (2 / p) * Λ) ∧
      Homogenization.Book.Ch02.LambdaSqInfinity Q s A ≤ Λ ∧
      (Homogenization.Book.Ch02.lambdaSqInfinity Q s A)⁻¹ ≤ Λ

end HDHC.Plane
