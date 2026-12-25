import HDHCPlane.Defs.Local

/-!
# Lemma `l:local`: localization

Inputs: LocalProjection, Caccioppoli, DualEllipse, AverageBounds, GaussMixture, HeatPotential.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S19, `l:local`, for one sample. Let `y ∈ ℝ²`, `r > 0`, `X̂ = max(r, 𝒳(y))` and `ϱ ≥ C₁ Λ^{m₁}
X̂`, let `T` be the side that belongs to `ϱ`, and let `u` be the pair of local functions on the cube
`U_k` with `y ∈ P_k`. There is a matrix `𝖷` with `|𝖷| ≤ C Λ^m ω(y)` and `|G(y) - (I + V_r(y)) (I -
𝖷)| + |F(y) - (s̄ + W_r(y)) (I - 𝖷)|` `≤ C Λ^m [(X̂/r)² (X̂/ϱ)^{99/100} ω(y) + (1 + ω(y)) (r/ϱ)^N]`.
Here `C₁, m₁, m` depend on `γ`, and `C` on `γ` and `N`. -/
def Localization.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ (C₁ : ℝ) (m₁ m : ℕ), 1 ≤ C₁ ∧ ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential) (X H : (Fin 2 → ℤ) → ℝ),
      IsHomSample c Λ sbar a φ σ X H → ∀ (y : Vec 2) (r ϱ T : ℝ) (u : Potential), 0 < r → 2 ≤ ϱ →
        C₁ * Λ ^ m₁ * max r (X (nearest 1 y)) ≤ ϱ → IsLocalSide Λ ϱ T →
        IsLocalPair T (nearest T y) a u →
          ∃ Ξ : Mat 2, opNorm Ξ ≤ C * Λ ^ m * localOsc T φ y ∧
            opNorm (localG (shape sbar) r ϱ u y - (1 + heatGrad (shape sbar) r φ y) * (1 - Ξ)) +
              opNorm (localF a.field (shape sbar) r ϱ u y -
                (sbar + rot * heatGrad (shape sbar) r σ y) * (1 - Ξ)) ≤
              C * Λ ^ m *
                ((max r (X (nearest 1 y)) / r) ^ 2 *
                    (max r (X (nearest 1 y)) / ϱ) ^ (99 / 100 : ℝ) * localOsc T φ y +
                  (1 + localOsc T φ y) * (r / ϱ) ^ N)

end HDHC.Plane
