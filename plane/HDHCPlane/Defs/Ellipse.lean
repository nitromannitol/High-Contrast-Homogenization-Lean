import HDHCPlane.Defs.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Ellipses

The ellipses are functions of the matrix `𝐪`, so that the facts about kernels do not mention the
homogenized matrix. In the applications `𝐪 = shape s̄`.
-/

open MeasureTheory

namespace HDHC.Plane

noncomputable section

/-- The rotation `R` by a right angle. -/
def rot : Mat 2 := !![0, -1; 1, 0]

/-- `𝐪 = λ_min(s)^{-1/2} s^{1/2}` for a symmetric positive definite matrix `s`. Here `λ_min(s)^{-1}
= |s⁻¹|`. -/
def shape (s : Mat 2) : Mat 2 := √(opNorm s⁻¹) • psdSqrt s

/-- `|𝐪⁻¹ x|²`. -/
def gaugeSq (q : Mat 2) (x : Vec 2) : ℝ := vecNormSq (matVecMul q⁻¹ x)

/-- `E_r(y) = {x : |𝐪⁻¹ (x - y)| < r}`, for `r > 0`. It is open. -/
def ellipse (q : Mat 2) (y : Vec 2) (r : ℝ) : Set (Vec 2) := {x | gaugeSq q (x - y) < r ^ 2}

/-- `𝐪` is symmetric with `I ≤ 𝐪 ≤ Λ I`. -/
structure IsShape (q : Mat 2) (Λ : ℝ) : Prop where
  isSymm : q.transpose = q
  one_le : ∀ x : Vec 2, vecNormSq x ≤ vecDot x (matVecMul q x)
  le : ∀ x : Vec 2, vecDot x (matVecMul q x) ≤ Λ * vecNormSq x

/-- The radius `r ≥ 1` is admissible at `y` for the field `𝐚`: `E_{2r}(y)` is contained in a
`Λ`-good cube of side `T ∈ [8 Λ r, 24 Λ r)`. -/
def IsAdmissible (γ Λ : ℝ) (q : Mat 2) (a : CoeffSpace 2) (y : Vec 2) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ Q : Cube 2, IsGood γ Λ Q a ∧ ellipse q y (2 * r) ⊆ Q.toSet ∧
    8 * Λ * r ≤ Q.side ∧ Q.side < 24 * Λ * r

end

end HDHC.Plane
