import HDHCPlane.Defs.Boundary

/-!
# Lemma `l:bdry`: the boundary terms

Inputs: DualCube, ProductCube, Growth, GaussKernel, GoodSymmetry.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S32, `l:bdry`. For odd `L ≥ 5` and `|p| = 1` there is a random variable `𝓑_1 ≥ 0` with `𝔼 𝓑_1² ≤
C Λ^m / L` such that `|ℓ_1| + |ℓ_3| ≤ 𝓑_1 Y`, `Y = ‖s^{1/2} ∇v‖_{Q_L}`, for every sample in `Ω₀` and
every solution `v ∈ H¹(Q_L)` for `𝐚ᵀ`. Here `C = C(γ, K)`, `m = m(γ)`, and `C` depends also on the
constant `C₀` of the cut-off functions. -/
def BoundaryTerms.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m : ℕ, ∀ (M : ℝ≥0∞ → ℝ) (C₀ : ℝ), ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ (L : ℕ) (t η : Vec 2 → ℝ) (p : Vec 2), Odd L → 5 ≤ L → IsCutoff C₀ L t η → vecLen p = 1 →
        ∃ B : CoeffSpace 2 → ℝ, Measurable B ∧ (∀ a, 0 ≤ B a) ∧
          ∫⁻ a, ENNReal.ofReal (B a ^ 2) ∂P ≤ ENNReal.ofReal (C * Λ ^ m / L) ∧
          ∀ a ∈ D.Ω, ∀ v : H1Function (centeredCube 2 L).toSet,
            IsWeakSol (transposeCoeff a).field (centeredCube 2 L).toSet v.grad →
              |ellOne L (transposeCoeff a).field D.sbar η p v.grad| +
                  |ellThree L (transposeCoeff a).field D.q η ((D.phi a).valAt p)
                    ((D.sig a).valAt p) v.grad| ≤
                energyNorm (transposeCoeff a).field (centeredCube 2 L).toSet v.grad * B a

end HDHC.Plane
