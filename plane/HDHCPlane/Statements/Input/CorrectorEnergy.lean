import HDHCPlane.Defs.Data

/-!
# Lemma `l:energy`: energy and sublinearity of the correctors

With the hypothesis (e:pl.weak0). It is a statement on one sample, with a general matrix `𝐪`.

Inputs: PoincareCube, Caccioppoli, GoodSymmetry.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S12, `l:energy`. The functions `φ_e` have (b) of `p:input` on the ellipses of `𝐪`, the cube
`Q_{3^i}` is `Λ`-good if `3^i ≥ X`, and for `r ≥ X`, `ψ ∈ H¹₀(E_r)` and `η, e ∈ ℝ²` `|∫ ψ η · ∇φ_e|
≤ Λ |e| (X/r)^κ r |η| (‖ψ‖₂ + r ‖∇ψ‖₂)`. Then `‖s^{1/2}(e + ∇φ_e)‖_{E_r} ≤ C Λ^m |e|` for `r ≥ X`,
and `r⁻¹ ‖φ_e - ⨍_{E_r} φ_e‖_{E_r} → 0`. Here `C, m` depend on `γ` only, not on `κ > 0`. -/
def CorrectorEnergy.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (κ Λ X : ℝ) (q : Mat 2) (a : CoeffSpace 2) (φ : Potential), 0 < κ → 1 ≤ Λ → 1 ≤ X →
      IsShape q Λ →
      (∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) →
      (∀ e : Vec 2, IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x) →
      (∀ e : Vec 2, Filter.Tendsto
        (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse q 0 r) (φ.valAt e))
        Filter.atTop (nhds 0)) →
      (∀ i : ℤ, X ≤ (3 : ℝ) ^ i → IsGood γ Λ (latticeCube 0 i) a) →
      (∀ r : ℝ, X ≤ r → ∀ (ψ : H10Function (ellipse q 0 r)) (η e : Vec 2),
        |∫ x in ellipse q 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
          Λ * vecLen e * (X / r) ^ κ * r * vecLen η *
            (intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad)) →
        ∀ e : Vec 2,
          (∀ r : ℝ, X ≤ r →
            energyNorm a.field (ellipse q 0 r) (fun x => e + φ.gradAt e x) ≤
              C * Λ ^ m * vecLen e) ∧
          Filter.Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse q 0 r) (φ.valAt e))
            Filter.atTop (nhds 0)

end HDHC.Plane
