import HDHCPlane.Defs.Basic

/-!
# Lemma `l:dualcube`: duality on a good cube

Inputs: PairBound, GoodSymmetry, Poincaré on cubes (library).
-/

open MeasureTheory

namespace HDHC.Plane

/-- S5, `l:dualcube`. For a `Λ`-good cube `Q` of side `h`, a solution `w ∈ H¹(Q)`, `ψ ∈ H¹(Q)` and
`b ∈ ℝ⁴`: `|⨍_Q ψ b · Z_w| ≤ C √Λ |b| (|ψ_Q| + h ‖∇ψ‖_Q) ⟨Z_w⟩_Q`, `C = C(γ)`. The text has a test
function with values in `ℝ⁴`; it is a sum of four functions `ψ b`. -/
def DualCube.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            C * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad)

end HDHC.Plane
