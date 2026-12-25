import HDHCPlane.Defs.Local

/-!
# Lemma `l:meas`: measurable local solutions

Inputs: classical H¹ theory, Galerkin approximation.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S18, `l:meas`. Let `U` be an open cube and `ψ₀` an affine function. For every sample the
projection `u` of `ψ₀` on the closure of the solutions in `H¹(U)` exists; it is in `H¹_loc(U)` and
is a solution. For every such choice and every bounded measurable `k` that vanishes off a compact
subset of `U`, the integrals `∫ k ∇u` and `∫ k 𝐚 ∇u` are measurable for the σ-field of the
restriction of `𝐚` to `U`. -/
def LocalProjection.Stmt : Prop :=
  ∀ Q : Cube 2, 0 < Q.side → ∀ (e : Vec 2) (c₀ : ℝ),
    (∀ a : CoeffSpace 2, ∃ (u : Vec 2 → ℝ) (du : Vec 2 → Vec 2),
      IsLocalProjection Q.toSet a (fun x => vecDot e x + c₀) u du) ∧
    ∀ (u : CoeffSpace 2 → Vec 2 → ℝ) (du : CoeffSpace 2 → Vec 2 → Vec 2),
      (∀ a, IsLocalProjection Q.toSet a (fun x => vecDot e x + c₀) (u a) (du a)) →
      ∀ (k : Vec 2 → ℝ) (K : Set (Vec 2)), Measurable k → (∃ B : ℝ, ∀ x, |k x| ≤ B) →
        IsCompact K → K ⊆ Q.toSet → (∀ x, x ∉ K → k x = 0) → ∀ j : Fin 2,
          Measurable[coeffSigma 2 Q.toSet] (fun a => ∫ x, k x * du a x j) ∧
          Measurable[coeffSigma 2 Q.toSet]
            fun a : CoeffSpace 2 => ∫ x, k x * matVecMul (a.field x) (du a x) j

end HDHC.Plane
