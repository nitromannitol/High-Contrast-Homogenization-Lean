import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:kernel` (ii): the Gaussian as a mixture of bumps

Part.

Inputs: Gamma law (Mathlib).
-/

open MeasureTheory

namespace HDHC.Plane

/-- S15 (ii). `μ_r` is a probability measure on `(0, ∞)`, `g_{r²} = ∫ β_s μ_r(ds)`,
`μ_r((ϱ, ∞)) ≤ C_N (r/ϱ)^N` for every `N`, and `∫ (r/s)^i μ_r(ds) ≤ C` for real `i ∈ [0, 3]`. The
constants are numerical. -/
def GaussMixture.Stmt : Prop :=
  (∀ r : ℝ, 0 < r → IsProbabilityMeasure (mixLaw r) ∧ mixLaw r (Set.Iic 0) = 0) ∧
  (∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ r : ℝ, 0 < r → ∀ x,
    Integrable (fun s => bump q s x) (mixLaw r) ∧
      ∫ s, bump q s x ∂(mixLaw r) = gauss q (r ^ 2) x) ∧
  (∀ N : ℕ, ∃ C : ℝ, ∀ r ϱ : ℝ, 0 < r → 0 < ϱ →
    (mixLaw r).real (Set.Ioi ϱ) ≤ C * (r / ϱ) ^ N) ∧
  ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ i : ℝ, 0 ≤ i → i ≤ 3 →
    Integrable (fun s => (r / s) ^ i) (mixLaw r) ∧ ∫ s, (r / s) ^ i ∂(mixLaw r) ≤ C

end HDHC.Plane
