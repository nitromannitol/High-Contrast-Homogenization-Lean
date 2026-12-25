import HDHCPlane.Defs.Basic

/-!
# Lemma `l:euler`

Inputs: CoarseGraining: response maximizer, first variation.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S3, `l:euler`. For a cube `Q`, a symmetric matrix `G` and `p ∈ ℝ²` there is a solution `v ∈
H¹(Q)` of `-div (𝐚 ∇v) = 0` with `A(Q; 𝐚ᵀ)[(p, G p)] - 2 p · G p = ⨍_Q ∇v · s ∇v = ℓ(v)`, `ℓ(v) =
⨍_Q (G p · ∇v - p · 𝐚 ∇v)`. By (e:pl.ohm), the left side is the infimum of `⨍_Q |G p + F - 𝐚ᵀ (p +
∇u)|²_{s⁻¹}` over the competitors of (1.1). -/
def Euler.Stmt : Prop :=
  ∀ (Q : Cube 2), 0 < Q.side → ∀ (a : CoeffSpace 2) (G : Mat 2), G.transpose = G →
    ∀ p : Vec 2, ∃ v : H1Function Q.toSet, IsWeakSol a.field Q.toSet v.grad ∧
      responseForm Q.toSet (transposeCoeff a).field (p, matVecMul G p) -
          2 * vecDot p (matVecMul G p) =
        volumeAverage Q.toSet
          (fun x => vecDot (v.grad x) (matVecMul (symmPart (a.field x)) (v.grad x))) ∧
      volumeAverage Q.toSet
          (fun x => vecDot (v.grad x) (matVecMul (symmPart (a.field x)) (v.grad x))) =
        volumeAverage Q.toSet (fun x => vecDot (matVecMul G p) (v.grad x) -
          vecDot p (matVecMul (a.field x) (v.grad x)))

end HDHC.Plane
