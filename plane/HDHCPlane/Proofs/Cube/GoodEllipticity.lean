import HDHC.Defs.SanityLinear
import HDHC.Bridge.Response
import HDHCPlane.Proofs.Cube.GoodEllipticity.Series
import HDHCPlane.Statements.Cube.GoodEllipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic

/-!
# Lemma `l:ell`, proof

Proof of `HDHC.Plane.GoodEllipticity.Stmt`. The norms of the two diagonal blocks on a descendant are
read off from the form of `A(Q')`; the rest is the geometric series of
`GoodEllipticity/Series.lean`.
-/

open MeasureTheory Homogenization.Book.Ch02
open Homogenization (TriadicCube descendantsAtDepth descendantsAtScale childCubes openCubeSet)

namespace HDHC.Plane

namespace P2

/-- The bounds of `l:ell` for a field `B` whose matrices `A(Q'; B)` satisfy the bound of a
`Λ`-good cube. -/
theorem ellipticity_le_of_form_bound {γ Λ : ℝ} (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (Q : TriadicCube 2)
    (B : CoeffField 2) (A : TriadicCoeffFamily 2)
    (hAB : ∀ R : TriadicCube 2, (A.coeffOn R).toCoeffField =ᵐ[volume.restrict (openCubeSet R)] B)
    (hB : ∀ Q' : Cube 2, IsTriadicDescendant (Cube.ofLib Q) Q' → ∀ b : BlockVec 2,
      blockForm (responseMatrix Q'.toSet B) b ≤
        Λ * ((Cube.ofLib Q).side / Q'.side) ^ γ * (vecNormSq b.1 + vecNormSq b.2))
    (s : ℝ) (hs : γ / 2 < s) :
    (∀ p : ℝ, 1 ≤ p →
      LambdaSqFinite Q s p A ≤
        ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) ^ (2 / p) * Λ ∧
      (lambdaSqFinite Q s p A)⁻¹ ≤
        ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) ^ (2 / p) * Λ) ∧
    LambdaSqInfinity Q s A ≤ Λ ∧ (lambdaSqInfinity Q s A)⁻¹ ≤ Λ := by
  refine ellipticity_le_of_depth_bound hγ hΛ Q A (fun n R hR => ?_) s hs
  have hdepth : R ∈ descendantsAtDepth Q n := by
    have h1 : Q.scale - (n : ℤ) ≤ Q.scale := by omega
    simpa [descendantsAtScale, h1] using hR
  obtain ⟨hdesc, hscale⟩ := descendant_of_mem_depth hdepth
  have hside : (Cube.ofLib Q).side / (Cube.ofLib R).side = (3 : ℝ) ^ n := by
    change (3 : ℝ) ^ Q.scale / (3 : ℝ) ^ R.scale = _
    rw [← zpow_sub₀ three_ne_zero, hscale, sub_sub_cancel, zpow_natCast]
  have hM : responseMatrix (Cube.ofLib R).toSet B =
      BlockMat.ofLib (coarseBlockMatrix (cubeDomain R) (A.coeffOn R)) := by
    rw [Cube.toSet_ofLib, ← responseMatrix_congr_ae (hAB R)]
    exact responseMatrix_eq_book (U := cubeDomain R) (A.coeffOn R)
  have hbound : ∀ b : BlockVec 2, blockForm (responseMatrix (Cube.ofLib R).toSet B) b ≤
      Λ * (3 : ℝ) ^ (γ * n) * (vecNormSq b.1 + vecNormSq b.2) := by
    intro b
    refine (hB _ hdesc b).trans (le_of_eq ?_)
    rw [hside, mul_comm γ, Real.rpow_natCast_mul (by norm_num)]
  have h0 : 0 ≤ Λ * (3 : ℝ) ^ (γ * n) := by positivity
  constructor
  · refine (opNorm_le_iff (bCoarse_posDef _ _).posSemidef h0).2 fun x => ?_
    have h := hbound (x, 0)
    rw [hM] at h
    simpa [blockForm, blockVecDot, blockMatVecMul, BlockMat.ofLib, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec, vecNormSq] using h
  · refine (opNorm_le_iff (sigmaStarInvCoarse_posDef _ _).posSemidef h0).2 fun x => ?_
    have h := hbound (0, x)
    rw [hM] at h
    simpa [blockForm, blockVecDot, blockMatVecMul, BlockMat.ofLib, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec, vecNormSq] using h

end P2

theorem GoodEllipticity.proof : GoodEllipticity.Stmt := by
  intro γ Λ Q a A hγ _ hA hgood s hs
  exact P2.ellipticity_le_of_form_bound hγ (zero_le_one.trans hgood.one_le) Q a.field A hA
    hgood.bound s hs

end HDHC.Plane
