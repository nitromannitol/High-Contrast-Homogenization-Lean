import HDHCPlane.Defs.Ellipse

/-!
# Lemma `l:prod`: products on a good cube

Inputs: DualCube, PoincareCube, GoodSymmetry.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S7, `l:prod`. Let `ϑ = 1 / (2 - γ)`, let `Q` be `Λ`-good for `𝐚` with side `h`, `w ∈ H¹(Q)` a
solution for `𝐚` with the pair `Z`, and `w' ∈ H¹(Q)` a solution for `𝐛 ∈ {𝐚, 𝐚ᵀ}` with the pair
`Z'`. Let `f ∈ H¹(Q)` with `∇f = ∇w'` or `R ∇f = 𝐛 ∇w'`, `v = f + p · x + c`, and let `|η| ≤ N` and
`|η(x) - η(y)| ≤ L |x - y|` on `Q`. Then for `b ∈ ℝ⁴` `|⨍_Q η v b · Z| ≤ C √Λ |b| ⟨Z⟩_Q (𝖠 + 𝖠^{1-ϑ}
𝖡^ϑ)`, `𝖠 = N ‖v‖_Q`, `𝖡 = √Λ h (N (⟨Z'⟩_Q + |p|) + L ‖v‖_Q)`. The text has the components of `Z`,
which are the cases of unit vectors `b`, and the least `N` and `L`; the right side is increasing in
both. -/
def ProductCube.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (Q : Cube 2) (a a' : CoeffSpace 2), IsGood γ Λ Q a → a' = a ∨ a' = transposeCoeff a →
      ∀ w w' f : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        IsWeakSol a'.field Q.toSet w'.grad →
        (f.grad =ᵐ[volume.restrict Q.toSet] w'.grad ∨
          (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
            fun x => matVecMul (a'.field x) (w'.grad x)) →
        ∀ (p : Vec 2) (c₀ N L : ℝ) (η : Vec 2 → ℝ), (∀ x ∈ Q.toSet, |η x| ≤ N) →
          (∀ x ∈ Q.toSet, ∀ y ∈ Q.toSet, |η x - η y| ≤ L * vecLen (x - y)) →
          ∀ b : BlockVec 2,
            let v : Vec 2 → ℝ := fun x => f.toFun x + vecDot p x + c₀
            let A : ℝ := N * l2Norm Q.toSet v
            let B : ℝ := √Λ * Q.side *
              (N * (pairNorm a'.field Q.toSet (solPair a'.field w'.grad) + vecLen p) +
                L * l2Norm Q.toSet v)
            |volumeAverage Q.toSet
                fun x => η x * v x * blockVecDot b (solPair a.field w.grad x)| ≤
              C * √Λ * pairLen b * pairNorm a.field Q.toSet (solPair a.field w.grad) *
                (A + A ^ (1 - 1 / (2 - γ)) * B ^ (1 / (2 - γ)))

end HDHC.Plane
