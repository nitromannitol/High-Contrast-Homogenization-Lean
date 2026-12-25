import HDHCPlane.Defs.Data

/-!
# Lemma `l:growth`: growth of correctors and stream functions

Inputs: PoincareCube, the predicate IsHomSample.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S16, `l:growth`. For every `y` and `e` there are constants `c₁, c₂`, which depend on the sample,
with `∫_{E_r(y)} (φ_e - c₁)² + (σ_e - c₂)² ≤ C Λ^m |e|² r⁴` for all `r ≥ 𝒳(y)`; `C, m` depend on `γ`
only. -/
def Growth.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential) (X H : (Fin 2 → ℤ) → ℝ),
      IsHomSample c Λ sbar a φ σ X H → ∀ y e : Vec 2, ∃ c₁ c₂ : ℝ, ∀ r : ℝ, X (nearest 1 y) ≤ r →
        ∫ x in ellipse (shape sbar) y r, ((φ.valAt e x - c₁) ^ 2 + (σ.valAt e x - c₂) ^ 2) ≤
          C * Λ ^ m * vecNormSq e * r ^ 4

end HDHC.Plane
