import HDHCPlane.Defs.Ellipse

/-!
# Lemma `l:poinc`: Poincaré's inequality on a good cube

Inputs: PairBound, multiscale Poincaré inequality (CoarseGraining).
-/

open MeasureTheory

namespace HDHC.Plane

/-- S6, `l:poinc`. For a `Λ`-good cube `Q` of side `h`, a solution `w ∈ H¹(Q)` and `f ∈ H¹(Q)` with
`∇f = ∇w` or `R ∇f = 𝐚 ∇w`: `‖f - f_Q‖_Q ≤ C √Λ h ⟨Z_w⟩_Q`, `C = C(γ)`. -/
def PoincareCube.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ f : H1Function Q.toSet,
          (f.grad =ᵐ[volume.restrict Q.toSet] w.grad ∨
            (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
              fun x => matVecMul (a.field x) (w.grad x)) →
          oscNorm Q.toSet f.toFun ≤
            C * √Λ * Q.side * pairNorm a.field Q.toSet (solPair a.field w.grad)

end HDHC.Plane
