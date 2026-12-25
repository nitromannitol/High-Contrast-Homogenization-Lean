import HDHCPlane.Defs.Basic

/-!
# Lemma `l:pair`

Inputs: CoarseGraining: coarse-graining estimates.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S4, `l:pair`. For a solution `w ∈ H¹(Q)`, `|⨍_Q Z_w|² ≤ |A(Q; 𝐚)| ⟨Z_w⟩_Q²`. The norm of the
positive definite matrix `A(Q; 𝐚)` is the least `t` with `A(Q; 𝐚) ≤ t I`, so it is written with any
such `t`. -/
def PairBound.Stmt : Prop :=
  ∀ (Q : Cube 2), 0 < Q.side → ∀ (a : CoeffSpace 2) (t : ℝ),
    (∀ b : BlockVec 2, blockForm (responseMatrix Q.toSet a.field) b ≤
      t * (vecNormSq b.1 + vecNormSq b.2)) →
    ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
      vecNormSq (fun i => volumeAverage Q.toSet fun x => w.grad x i) +
        vecNormSq (fun i => volumeAverage Q.toSet fun x =>
          matVecMul (a.field x) (w.grad x) i) ≤
        t * pairNorm a.field Q.toSet (solPair a.field w.grad) ^ 2

end HDHC.Plane
