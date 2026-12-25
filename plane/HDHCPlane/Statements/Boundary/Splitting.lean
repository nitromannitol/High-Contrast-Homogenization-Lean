import HDHCPlane.Defs.Boundary

/-!
# Lemma `l:split`: splitting of `ℓ(v)`

Inputs: HeatPotential, Growth.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S31, `l:split`, for one sample `𝐚` with correctors `φ_p, σ_p`, and a solution `v ∈ H¹(Q_L)` for
`𝐚ᵀ`: `⨍_{Q_L} (s̄ p · ∇v - p · 𝐚ᵀ ∇v) = ℓ_1 + ℓ_2 + ℓ_3`. -/
def Splitting.Stmt : Prop :=
  ∀ c : Consts, c.IsValid →
    ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential) (X H : (Fin 2 → ℤ) → ℝ),
      IsHomSample c Λ sbar a φ σ X H →
      ∀ (C₀ : ℝ) (L : ℕ) (t η : Vec 2 → ℝ), 5 ≤ L → IsCutoff C₀ L t η →
        ∀ (p : Vec 2) (v : H1Function (centeredCube 2 L).toSet),
          IsWeakSol (transposeCoeff a).field (centeredCube 2 L).toSet v.grad →
            volumeAverage (centeredCube 2 L).toSet (fun x =>
                vecDot (matVecMul sbar p) (v.grad x) -
                  vecDot p (matVecMul ((transposeCoeff a).field x) (v.grad x))) =
              ellOne L (transposeCoeff a).field sbar η p v.grad +
                ellTwo L (transposeCoeff a).field (shape sbar) t η (φ.valAt p) (σ.valAt p) v.grad +
                ellThree L (transposeCoeff a).field (shape sbar) η (φ.valAt p) (σ.valAt p) v.grad

end HDHC.Plane
