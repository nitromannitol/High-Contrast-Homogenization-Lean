import HDHCPlane.Defs.Ellipse

/-!
# Lemma `l:disc`: duality on an ellipse

Inputs: DualCube, GoodSymmetry.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S10, `l:disc`. Let `I ≤ 𝐪 ≤ Λ I`, `r` admissible at `y`, `w ∈ H¹(E_{2r}(y))` a solution, `b ∈
ℝ⁴`, and `ψ ∈ H¹(ℝ²)` with `ψ = 0` outside `E_r(y)`. Then `|∫ ψ b · Z_w| ≤ C Λ² r |b| (‖ψ‖₂ + r
‖∇ψ‖₂) ⟨Z_w⟩_{E_{2r}(y)}`, `C = C(γ)`. -/
def DualEllipse.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (q : Mat 2) (a : CoeffSpace 2) (y : Vec 2) (r : ℝ), 1 ≤ Λ → IsShape q Λ →
      IsAdmissible γ Λ q a y r →
      ∀ w : H1Function (ellipse q y (2 * r)), IsWeakSol a.field (ellipse q y (2 * r)) w.grad →
        ∀ (ψ : H1Function (Set.univ : Set (Vec 2))) (b : BlockVec 2),
          (∀ x, x ∉ ellipse q y r → ψ.toFun x = 0) →
          |∫ x in ellipse q y r, ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            C * Λ ^ 2 * r * pairLen b *
              (intNorm Set.univ ψ.toFun + r * intNormVec Set.univ ψ.grad) *
              pairNorm a.field (ellipse q y (2 * r)) (solPair a.field w.grad)

end HDHC.Plane
