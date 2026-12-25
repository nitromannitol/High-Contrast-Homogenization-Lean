import HDHCPlane.Defs.Basic

/-!
# Lemma `l:cacc`: the Caccioppoli inequality on a good cube

Inputs: GoodEllipticity, coarseCaccioppoliTheory (CoarseGraining).
-/

open MeasureTheory

namespace HDHC.Plane

/-- S11, `l:cacc`. Let `Q` be a `Λ`-good cube of side `h`, `Q⁻` the open cube of side `h/9` with the
same center, and `w ∈ H¹(Q)` a solution. Then
`‖s^{1/2} ∇w‖_{Q⁻} ≤ C Λ^{1/(1-γ)} h⁻¹ ‖w - c‖_Q` for every real `c`, `C = C(γ)`. -/
def Caccioppoli.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad → ∀ c₀ : ℝ,
        energyNorm a.field (Cube.toSet ⟨Q.center, Q.side / 9⟩) w.grad ≤
          C * Λ ^ (1 / (1 - γ)) * Q.side⁻¹ * l2Norm Q.toSet fun x => w.toFun x - c₀

end HDHC.Plane
