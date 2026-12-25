import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:avg` (iii), (iv): bounds of the averages

Part.

Inputs: DualEllipse, BumpKernel, GaussMixture, HeatPotential, Growth.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S17 (iii), (iv), for one sample. For `s > 0` the averages of `V_e` and `W_e` against `β_s(· -
y)` are at most `C Λ^m |e| (𝒳(y)/s)^κ` if `s ≥ 𝒳(y)` and `C Λ^m |e| (𝒳(y)/s)²` if `s < 𝒳(y)`. For `r
≥ 1`, `|V_r(y)| + |W_r(y)| ≤ C Λ^m 𝒳(y)² r^{-κ}`. -/
def AverageBounds.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential) (X H : (Fin 2 → ℤ) → ℝ),
      IsHomSample c Λ sbar a φ σ X H → ∀ y : Vec 2,
        (∀ (s : ℝ) (e : Vec 2) (j : Fin 2), 0 < s →
          (X (nearest 1 y) ≤ s →
            |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
              |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
                C * Λ ^ m * vecLen e * (X (nearest 1 y) / s) ^ c.κ) ∧
          (s < X (nearest 1 y) →
            |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
              |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
                C * Λ ^ m * vecLen e * (X (nearest 1 y) / s) ^ 2)) ∧
        ∀ r : ℝ, 1 ≤ r →
          opNorm (heatGrad (shape sbar) r φ y) + opNorm (rot * heatGrad (shape sbar) r σ y) ≤
            C * Λ ^ m * X (nearest 1 y) ^ 2 * r ^ (-c.κ)

end HDHC.Plane
