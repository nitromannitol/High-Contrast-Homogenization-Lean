import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:kernel` (i): the Gaussian kernels

Part.

Inputs: Gaussian integrals (Mathlib).
-/

open MeasureTheory

namespace HDHC.Plane

/-- S15 (i). `g_t` is a smooth positive probability density, `g_t * g_{t'} = g_{t + t'}`, `∂_t g_t =
div (𝐪² ∇g_t)`, `|∇^j g_t| ≤ C_j t^{-j/2} g_{2t}` and `‖𝐪² ∇g_t‖_{L¹} ≤ C Λ t^{-1/2}`. The constants
are numerical. The derivatives of order `j` are measured with the operator norm of the maximum norm;
this changes `C_j` only. -/
def GaussKernel.Stmt : Prop :=
  (∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 0 < t →
    ContDiff ℝ (⊤ : ℕ∞) (gauss q t) ∧ (∀ x, 0 < gauss q t x) ∧ Integrable (gauss q t) ∧
    ∫ x, gauss q t x = 1 ∧
    (∀ t' : ℝ, 0 < t' → ∀ x, ∫ z, gauss q t' (x - z) * gauss q t z = gauss q (t + t') x) ∧
    ∀ x, HasDerivAt (fun τ => gauss q τ x)
      (∑ i, ∑ j, (q * q) i j * hess (gauss q t) x i j) t) ∧
  (∀ j : ℕ, ∃ C : ℝ, ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 0 < t → ∀ x,
    ‖iteratedFDeriv ℝ j (gauss q t) x‖ ≤ C * t ^ (-(j / 2) : ℝ) * gauss q (2 * t) x) ∧
  ∃ C : ℝ, ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 0 < t →
    Integrable (fun x => vecLen (matVecMul (q * q) (grad (gauss q t) x))) ∧
    ∫ x, vecLen (matVecMul (q * q) (grad (gauss q t) x)) ≤ C * Λ * t ^ (-(1 / 2) : ℝ)

end HDHC.Plane
